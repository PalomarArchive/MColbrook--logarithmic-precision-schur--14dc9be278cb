#!/usr/bin/python3
"""Change only NanoDa's checking-worker count, then run the pinned binary.

This executable is an optional local scheduling adapter. The default package
check uses the toolchain's unmodified generated configuration directly.
"""
import json
import os
import pathlib
import sys
import tempfile

binary, requested, source = sys.argv[1:]
workers = int(requested)
if not 1 <= workers <= 128:
    raise SystemExit("NanoDa worker count must lie in [1,128]")
configuration = json.loads(pathlib.Path(source).read_text(encoding="utf-8"))
if not isinstance(configuration, dict) or not isinstance(configuration.get("num_threads"), int):
    raise SystemExit("Expected the pinned Comparator's explicit NanoDa worker setting")
configuration["num_threads"] = workers
with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", suffix=".json", delete=False) as output:
    json.dump(configuration, output)
    destination = output.name
print("NanoDa worker configuration: " + json.dumps(configuration, sort_keys=True), flush=True)
os.execv(binary, [binary, destination])
