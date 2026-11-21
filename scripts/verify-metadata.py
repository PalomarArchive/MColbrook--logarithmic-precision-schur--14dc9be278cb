"""Validate JSON-form YAML metadata against the retained official v0.4 schema."""
import json
import pathlib
import jsonschema

root = pathlib.Path(__file__).resolve().parents[1]
metadata = json.loads((root / "formalization.yaml").read_text(encoding="utf-8"))
schema = json.loads((root / "sources/formalization-v0.4.schema.json").read_text(encoding="utf-8"))
jsonschema.validate(metadata, schema)
print("PASS: formalization.yaml satisfies the retained official v0.4 schema")
