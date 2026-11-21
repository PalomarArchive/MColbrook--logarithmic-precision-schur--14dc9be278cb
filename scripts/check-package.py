#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check the submission's static structure without building or trusting a proof.

This standard-library check complements Lean, the main axiom query and Lean
Comparator. A PASS here does not establish mathematical correctness or a
successful full Comparator result. Metadata uses JSON syntax, a YAML subset,
so the checker does not need a YAML dependency.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import sys
from typing import Any


ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MAIN_THEOREM = "SchurFormal.main_result"
MIB = 1024 * 1024
MAX_SOURCE_LINES = 10_000
MAX_CHALLENGE_LINES = 1_000
MAX_CHALLENGE_BYTES = 100 * 1024
MAX_PACKAGE_BYTES = 500 * MIB
COMPILED_SUFFIXES = {
    ".olean", ".ilean", ".o", ".obj", ".a", ".so", ".dll", ".dylib",
    ".exe", ".pyc", ".pyo", ".class", ".wasm", ".bc",
}
IGNORED_DIRECTORIES = {".git", ".lake", "__pycache__"}
EXPECTED_ROOT_FILES = (
    "Challenge.lean", "Solution.lean", "Schur/Model.lean", "Schur.lean",
    "lean-toolchain", "lakefile.toml", "lake-manifest.json", "comparator.json",
    "formalization.yaml", "LICENSE", "README.md", ".gitignore",
    "scripts/check-main.sh", "scripts/check-main-axioms.py",
    "scripts/verify-comparator.sh", "verification/FullMainAxioms.lean",
    "verification/source-inventory.json",
    "sources/mathlib-lean-toolchain",
)


def lean_code(text: str) -> str:
    """Blank nested comments and string literals while preserving newlines."""
    result: list[str] = []
    index = 0
    depth = 0
    string = False
    line_comment = False
    while index < len(text):
        char = text[index]
        pair = text[index:index + 2]
        if line_comment:
            if char == "\n":
                line_comment = False
                result.append("\n")
            else:
                result.append(" ")
            index += 1
        elif depth:
            if pair == "/-":
                depth += 1
                result.append("  ")
                index += 2
            elif pair == "-/":
                depth -= 1
                result.append("  ")
                index += 2
            else:
                result.append("\n" if char == "\n" else " ")
                index += 1
        elif string:
            if char == "\\" and index + 1 < len(text):
                result.append("  ")
                index += 2
            elif char == '"':
                result.append(" ")
                string = False
                index += 1
            else:
                result.append("\n" if char == "\n" else " ")
                index += 1
        elif pair == "--":
            line_comment = True
            result.append("  ")
            index += 2
        elif pair == "/-":
            depth = 1
            result.append("  ")
            index += 2
        elif char == '"':
            string = True
            result.append(" ")
            index += 1
        else:
            result.append(char)
            index += 1
    if depth or string:
        raise ValueError("unterminated Lean comment or string literal")
    return "".join(result)


def imports(text: str) -> list[str]:
    found: list[str] = []
    for line in lean_code(text).splitlines():
        match = re.match(r"^\s*(?:(?:public|private)\s+)?import\s+(.+)$", line)
        if match:
            for token in match.group(1).split():
                if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*", token):
                    raise ValueError(f"unsupported import token: {token}")
                found.append(token)
    return found


def version_key(toolchain: str) -> tuple[int, int, int, int, int] | None:
    match = re.fullmatch(r"leanprover/lean4:v(\d+)\.(\d+)\.(\d+)(?:-rc(\d+))?", toolchain)
    if not match:
        return None
    major, minor, patch = map(int, match.group(1, 2, 3))
    return major, minor, patch, 0 if match.group(4) else 1, int(match.group(4) or 0)


def check(root: Path) -> dict[str, Any]:
    errors: list[str] = []
    warnings: list[str] = []
    checks: list[str] = []

    def require(condition: bool, message: str) -> None:
        if not condition:
            errors.append(message)

    def read(relative: str) -> str:
        target = root / relative
        try:
            return target.read_text(encoding="utf-8")
        except (OSError, UnicodeError) as error:
            errors.append(f"Cannot read UTF-8 file {relative}: {error}")
            return ""

    def load_json(relative: str) -> Any:
        def unique_object(items: list[tuple[str, Any]]) -> dict[str, Any]:
            result: dict[str, Any] = {}
            for key, value in items:
                if key in result:
                    raise ValueError(f"duplicate object key: {key}")
                result[key] = value
            return result
        try:
            return json.loads(read(relative), object_pairs_hook=unique_object)
        except (ValueError, TypeError) as error:
            errors.append(f"Invalid JSON in {relative}: {error}")
            return None

    for relative in EXPECTED_ROOT_FILES:
        require((root / relative).is_file(), f"Missing required package file: {relative}")
    require(not (root / "lakefile.lean").exists(), "Use one root Lake configuration, not both lakefile.lean and lakefile.toml")
    require(not (root / ".gitmodules").exists(), "Submission must not depend on Git submodules")

    tracked_files: list[Path] = []
    total_bytes = 0
    for directory, directories, filenames in os.walk(root, followlinks=False):
        parent = Path(directory)
        directories[:] = [name for name in directories if name not in IGNORED_DIRECTORIES]
        if parent == root / "verification" and "local" in directories:
            directories.remove("local")  # Ignored output from local verification runs.
        for name in list(directories):
            target = parent / name
            if target.is_symlink():
                require(False, f"Symlink directory is not self-contained: {target.relative_to(root)}")
                directories.remove(name)
        for name in filenames:
            target = parent / name
            relative = target.relative_to(root).as_posix()
            tracked_files.append(target)
            try:
                total_bytes += target.lstat().st_size
            except OSError as error:
                errors.append(f"Cannot inspect {relative}: {error}")
                continue
            require(not target.is_symlink(), f"Symlink file is not self-contained: {relative}")
            if not target.is_symlink():
                try:
                    with target.open("rb") as stream:
                        require(not stream.read(128).startswith(b"version https://git-lfs.github.com/spec/v1"),
                                f"Git LFS pointer is not allowed: {relative}")
                except OSError as error:
                    errors.append(f"Cannot inspect file header {relative}: {error}")
            require(target.suffix.lower() not in COMPILED_SUFFIXES and not target.name.endswith((".olean.private", ".olean.server", ".trace")),
                    f"Compiled artifact outside .lake/.git: {relative}")
            require(not any(character in relative for character in ("\n", "\r", "\0", "\\")),
                    f"Unsafe repository filename: {relative!r}")
            require(not any(part in {"..", "."} for part in Path(relative).parts),
                    f"Unsafe repository path: {relative}")
            if target.suffix == ".lean":
                text = read(relative)
                require(len(text.splitlines()) <= MAX_SOURCE_LINES,
                        f"Lean source exceeds {MAX_SOURCE_LINES} lines: {relative}")
                try:
                    require(bool(re.match(r"^\s*module(?:\s|$)", lean_code(text))),
                            f"Lean source must begin with a module header: {relative}")
                except ValueError as error:
                    errors.append(f"Cannot inspect module header {relative}: {error}")
                require(not text.startswith("version https://git-lfs.github.com/spec/v1"),
                        f"Lean source is a Git LFS pointer: {relative}")
            elif target.suffix.lower() in {".py", ".sh", ".ps1", ".yml", ".yaml"} and (
                "scripts" in target.relative_to(root).parts or ".github" in target.relative_to(root).parts
            ):
                text = read(relative)
                host_pattern = r"(?i)(?:(?<![a-z])[a-z]:[\\/]|" + "/" + r"(?:home|Users|root)/|\b(?:\d{1,3}\.){3}\d{1,3}\b)"
                absolute_host = re.search(host_pattern, text)
                require(absolute_host is None, f"Machine-specific host/path in executable reproduction file: {relative}")
            if name == ".gitattributes":
                require(not re.search(r"\bfilter\s*=\s*lfs\b", read(relative)),
                        f"Git LFS configuration is not allowed: {relative}")
    require(total_bytes <= MAX_PACKAGE_BYTES,
            f"Package exceeds 500 MiB excluding .git/.lake/cache directories: {total_bytes} bytes")
    checks.append("file inventory, module headers, source-size limits, no external symlinks/submodules/LFS or compiled artifacts")

    challenge = read("Challenge.lean")
    require(len(challenge.encode("utf-8")) <= MAX_CHALLENGE_BYTES, "Challenge exceeds 100 KiB")
    require(len(challenge.splitlines()) <= MAX_CHALLENGE_LINES, "Challenge exceeds 1000 lines")
    if len(challenge.encode("utf-8")) > 32 * 1024 or len(challenge.splitlines()) > 300:
        warnings.append("Challenge exceeds the preferred 300 lines or 32 KiB; it remains below the hard size limits")

    try:
        model_code = lean_code(read("Schur/Model.lean"))
        challenge_code = lean_code(challenge)
        declaration = re.search(r"(?m)^\s*theorem\s+main_result\s*:\s*MainTheorem\s*:=", challenge_code)
        require(declaration is not None, "Challenge must contain the single named main_result comparison theorem")
        if declaration:
            challenge_definitions = challenge_code[:declaration.start()].strip()
            model_definitions = re.sub(r"\bend\s+SchurFormal\s*$", "", model_code).strip()
            require(challenge_definitions == model_definitions,
                    "Challenge definitions differ from the proof's Model definitions")
            require(not re.search(r"\b(?:sorry|admit|axiom|sorryAx)\b", challenge_definitions),
                    "Challenge contains a hole or custom axiom in its definitions")
            tail = challenge_code[declaration.end():]
            require(bool(re.fullmatch(r"\s*by\s+sorry\s+end\s+SchurFormal\s*", tail)),
                    "Challenge has content beyond its one intentional theorem hole")
        challenge_imports = imports(challenge)
        require(all(name.startswith("Mathlib.") or name.startswith("Init.") for name in challenge_imports),
                "Challenge must remain independent of local proof modules")
    except ValueError as error:
        errors.append(f"Cannot inspect Challenge/Model definitions: {error}")
    checks.append("separate Challenge, identical model definitions and one deliberate statement hole")

    closure: dict[str, Path] = {}
    pending = ["Solution"]
    while pending:
        module = pending.pop()
        if module in closure:
            continue
        relative = module.replace(".", "/") + ".lean"
        target = root / relative
        if not target.is_file():
            errors.append(f"Missing local source dependency: {relative}")
            continue
        closure[module] = target
        try:
            text = read(relative)
            code = lean_code(text)
            holes = re.findall(r"\b(?:sorry|admit|axiom|sorryAx|native_decide|run_tac|implemented_by|skipKernelTC|skipKernel|trustLevel)\b", code)
            require(not holes, f"Unproved/custom/native-trust construct in Solution closure: {relative}: {sorted(set(holes))}")
            for dependency in imports(text):
                if dependency == "Schur" or dependency.startswith("Schur."):
                    pending.append(dependency)
                elif dependency == "Challenge" or dependency.endswith("Challenge"):
                    errors.append(f"Solution imports a Challenge module through {relative}")
                else:
                    require(dependency.split(".")[0] in {"Init", "Mathlib", "Lean", "Std", "Batteries", "Aesop", "Qq"},
                            f"Unaccounted nonlocal import in {relative}: {dependency}")
        except ValueError as error:
            errors.append(f"Cannot inspect {relative}: {error}")
    solution_code = lean_code(read("Solution.lean"))
    require(bool(re.search(r"\btheorem\s+main_result\s*:\s*MainTheorem\s*:=", solution_code)),
            "Solution does not supply the exact main_result : MainTheorem declaration")
    checks.append("complete local Solution import closure and absence of explicit proof holes/custom axioms/native trust")

    inventory = load_json("verification/source-inventory.json")
    if isinstance(inventory, dict) and isinstance(inventory.get("files"), list):
        registered: set[str] = set()
        for item in inventory["files"]:
            if not isinstance(item, dict):
                errors.append("Source inventory contains a non-object entry")
                continue
            module = item.get("module")
            relative = item.get("file")
            if not isinstance(module, str) or not isinstance(relative, str):
                errors.append("Source inventory entry lacks its module/file names")
                continue
            require(module not in registered, f"Duplicate registered source module: {module}")
            registered.add(module)
            require(relative == module.replace(".", "/") + ".lean",
                    f"Registered source path does not match its module: {module}: {relative}")
            target = root / relative
            safe = target.resolve().is_relative_to(root)
            require(safe and target.is_file(), f"Missing or unsafe registered proof source: {relative}")
            if safe and target.is_file():
                require(isinstance(item.get("bytes"), int) and target.stat().st_size == item["bytes"],
                        f"Registered proof-source byte count changed: {relative}")
        require(registered == set(closure), "Registered source inventory differs from Solution's exact local import closure")
        require(inventory.get("local_proof_modules") == len(closure), "Registered local proof-module count is stale")
    else:
        errors.append("Source inventory must contain an object with its registered files list")
    checks.append("every registered proof source exists and matches the exact Solution import closure")

    configuration = load_json("comparator.json")
    if isinstance(configuration, dict):
        expected_keys = {"challenge_module", "solution_module", "theorem_names", "definition_names", "permitted_axioms"}
        require(set(configuration) == expected_keys, "Comparator config must contain only the five submission fields")
        require(configuration.get("challenge_module") == "Challenge", "Comparator Challenge module must be Challenge")
        require(configuration.get("solution_module") == "Solution", "Comparator Solution module must be Solution")
        require(configuration.get("theorem_names") == [MAIN_THEOREM], "Comparator must compare exactly the full main_result")
        require(configuration.get("definition_names") == [], "No definition comparison holes are needed")
        axioms = configuration.get("permitted_axioms")
        require(isinstance(axioms, list) and len(axioms) == 3 and set(axioms) == ALLOWED_AXIOMS,
                "Comparator must permit exactly propext, Classical.choice and Quot.sound")
    else:
        errors.append("Comparator configuration is not an object")

    toolchain = read("lean-toolchain").strip()
    key = version_key(toolchain)
    require(key is not None, "Toolchain must be a pinned leanprover/lean4 release or release-candidate tag")
    if key:
        require(key >= (4, 35, 0, 0, 2), "Toolchain is below the audited Palomar minimum v4.35.0-rc2")
    mathlib_toolchain = read("sources/mathlib-lean-toolchain").strip()
    require(mathlib_toolchain == toolchain,
            "Lean toolchain differs from the retained resolved Mathlib revision's lean-toolchain")
    manifest = load_json("lake-manifest.json")
    if isinstance(manifest, dict):
        packages = manifest.get("packages")
        require(isinstance(packages, list) and bool(packages), "Lake manifest has no pinned dependency packages")
        if isinstance(packages, list):
            for package in packages:
                if not isinstance(package, dict):
                    errors.append("Lake manifest package is not an object")
                    continue
                label = package.get("name", "<unnamed>")
                require(package.get("type") == "git", f"Dependency is not pinned Git source: {label}")
                url = package.get("url", "")
                github_url = re.fullmatch(r"https://github[.]com/([A-Za-z0-9][A-Za-z0-9-]*)/([A-Za-z0-9_.-]+)", url) if isinstance(url, str) else None
                require(github_url is not None and github_url.group(2).removesuffix(".git") not in {"", ".", ".."},
                        f"Dependency must have a credential-free https://github.com/owner/repository(.git) URL: {label}")
                require(bool(re.fullmatch(r"[0-9a-f]{40}", str(package.get("rev", "")))),
                        f"Dependency must resolve to a full 40-character revision: {label}")
            require(any(isinstance(package, dict) and package.get("name") == "mathlib" for package in packages),
                    "Pinned Mathlib dependency is absent")
    else:
        errors.append("Lake manifest is not an object")
    checks.append("main Comparator configuration, three permitted axioms and pinned public dependencies/toolchain")

    metadata = load_json("formalization.yaml")
    if isinstance(metadata, dict):
        def nonempty_string(value: Any) -> bool:
            return isinstance(value, str) and bool(value.strip())

        def nonempty_strings(value: Any) -> bool:
            return isinstance(value, list) and bool(value) and all(nonempty_string(item) for item in value)

        require(metadata.get("version") == "v0.4", "Metadata must use the audited v0.4 schema")
        project = metadata.get("project", {})
        require(isinstance(project, dict) and project.get("license") == "Apache-2.0",
                "Metadata must declare the package's Apache-2.0 SPDX licence")
        if isinstance(project, dict):
            require(nonempty_string(project.get("name")), "Metadata requires a nonempty project name")
            require(nonempty_string(project.get("description")), "Metadata requires a nonempty project description")
            require(nonempty_strings(project.get("authors")), "Metadata requires named human project authors")
            require(nonempty_strings(project.get("responsible_maintainers")), "Metadata requires named responsible human maintainers")
        classification = metadata.get("classification")
        require(isinstance(classification, dict) and any(
            nonempty_strings(classification.get(key)) for key in ("arxiv", "msc2020")
        ), "Metadata requires at least one nonempty arXiv or MSC classification")
        automation = metadata.get("automation")
        methods = automation.get("methods") if isinstance(automation, dict) else None
        require(isinstance(methods, list) and bool(methods), "Metadata must disclose at least one development method")
        if isinstance(methods, list):
            for method in methods:
                require(isinstance(method, dict) and nonempty_string(method.get("method")),
                        "Metadata development methods must identify their method")
                if isinstance(method, dict) and method.get("method") == "agent":
                    require(nonempty_strings(method.get("models")), "Agent development method must disclose the model information retained")
                    require(nonempty_string(method.get("tool_setup")), "Agent development method must disclose its tool setup")
        review = metadata.get("review")
        require(isinstance(review, dict) and nonempty_string(review.get("status")), "Metadata must disclose its review status")
        if isinstance(review, dict) and review.get("status") != "unchecked":
            require(nonempty_strings(review.get("reviewers")), "Reviewed metadata must identify its reviewers")
        sources = metadata.get("sources")
        require(isinstance(sources, list) and bool(sources), "Metadata must have a nonempty sources list")
        source_objects: list[dict[str, Any]] = []
        source_types = {"paper", "book", "web discussion", "folklore", "original-proof", "other"}
        relationships = {"formalizes", "adapts", "independently-proves", "background", "other"}
        for source in sources if isinstance(sources, list) else []:
            if not isinstance(source, dict):
                errors.append("Metadata source entry must be an object")
                continue
            source_objects.append(source)
            require(nonempty_string(source.get("title")), "Metadata sources require human-readable titles")
            require("type" not in source or source.get("type") in source_types,
                    "Metadata source type is outside Palomar's closed vocabulary")
            require(source.get("relationship") in relationships,
                    "Metadata source relationship is outside Palomar's closed vocabulary")
            location = source.get("location")
            if isinstance(location, str):
                relative = location.split(",", 1)[0].strip()
                if not relative.startswith(("https://", "http://")) and Path(relative).suffix in {".lean", ".tex", ".pdf", ".md", ".json"}:
                    target = root / relative
                    require(target.resolve().is_relative_to(root) and target.is_file(),
                            f"Missing or unsafe source registered by metadata: {relative}")
        original_mode = any(source.get("type") == "original-proof" for source in source_objects)
        if original_mode:
            require(all(source.get("relationship") == "other" for source in source_objects if source.get("type") == "original-proof"),
                    "Original-proof source entries must use relationship other")
            require(all(source.get("relationship") in {"background", "other"} for source in source_objects),
                    "Original-proof origin mode permits only background/other source relationships")
        else:
            require(any(source.get("relationship") in {"formalizes", "adapts", "independently-proves"} for source in source_objects),
                    "Source-based origin mode needs a formalizes/adapts/independently-proves source")
        status = metadata.get("status", {})
        results = status.get("main_results", []) if isinstance(status, dict) else []
        matches = [result for result in results if isinstance(result, dict) and result.get("declaration") == MAIN_THEOREM]
        require(len(matches) == 1, "Metadata must identify the one full main theorem")
        if matches:
            main = matches[0]
            require(main.get("file") == "Solution.lean", "Metadata main result file must be Solution.lean")
            require(main.get("sorry_count") == 0, "Metadata must state zero main-result proof holes")
            listed = main.get("axioms")
            require(isinstance(listed, list) and set(listed) <= ALLOWED_AXIOMS,
                    "Metadata lists an unsupported main-result axiom")
            require(main.get("comparator_config") == "comparator.json", "Metadata must point to the full comparator.json")
    else:
        errors.append("Metadata must be a JSON object written as valid YAML; use verify-metadata.py for full schema validation")
    licence = read("LICENSE")
    require("Apache License" in licence and "Version 2.0" in licence,
            "LICENSE must contain the Apache License Version 2.0 text")
    licence_name = re.compile(r"^(?:licen[cs]e|copying|unlicen[cs]e|ofl)(?:[._-].*)?$", re.IGNORECASE)
    require(sum(bool(licence_name.fullmatch(path.name)) and path.parent == root for path in tracked_files) == 1,
            "Keep one unambiguous top-level project licence")
    checks.append("metadata identity, classification, methods, reviews, source-origin profile, main result and Apache-2.0 declaration")

    return {
        "status": "PASS" if not errors else "FAIL",
        "scope": "Static packaging checks only; not a Lean kernel, axiom-closure or full Comparator check",
        "policy_checked": "Official Palomar submission requirements inspected 2026-11-20; minimum v4.35.0-rc2",
        "root": ".",
        "file_count": len(tracked_files),
        "package_bytes_excluding_build_caches": total_bytes,
        "solution_local_module_count": len(closure),
        "challenge_lines": len(challenge.splitlines()),
        "challenge_bytes": len(challenge.encode("utf-8")),
        "checks": checks,
        "warnings": warnings,
        "errors": errors,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--output", type=Path, help="Relative report path inside the package")
    arguments = parser.parse_args()
    root = arguments.root.resolve(strict=True)
    report = check(root)
    rendered = json.dumps(report, indent=2, ensure_ascii=False) + "\n"
    if arguments.output:
        output = arguments.output if arguments.output.is_absolute() else root / arguments.output
        output = output.resolve()
        if not output.is_relative_to(root):
            raise SystemExit("Report output must stay inside the package")
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_text(rendered, encoding="utf-8")
    print(rendered, end="")
    return 0 if report["status"] == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
