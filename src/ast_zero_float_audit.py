#!/usr/bin/env python3
"""AST-based zero-float audit for ARR-2026-3EXXMXJD119J1R6R v2.

Enforces zero floating-point literals, zero float() casts, and zero float-returning
math/numpy calls across src/ and tests/.
"""
from __future__ import annotations

import ast
import pathlib
import sys

FORBIDDEN_CALLS = {
    "float",
    "complex",
}

FORBIDDEN_MODULES = {
    "math",
    "cmath",
    "numpy",
    "scipy",
    "statistics",
}


def audit_file(path: pathlib.Path) -> list[str]:
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))
    violations: list[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(f"{path}:{node.lineno}: forbidden numeric literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_MODULES:
                    violations.append(f"{path}:{node.lineno}: forbidden float module import {alias.name!r}")
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in FORBIDDEN_MODULES:
                    violations.append(f"{path}:{node.lineno}: forbidden float module import from {node.module!r}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                violations.append(f"{path}:{node.lineno}: forbidden call {node.func.id}()")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in {"evalf", "n"}:
                # Allow SymPy exact string formatting only outside arithmetic, or ban everywhere in src/tests
                if node.func.attr == "evalf":
                    violations.append(f"{path}:{node.lineno}: forbidden .evalf() float evaluation")

    return violations


def main() -> int:
    repo_root = pathlib.Path(__file__).resolve().parent.parent
    targets = sorted(list((repo_root / "src").glob("*.py")) + list((repo_root / "tests").glob("*.py")))
    all_violations: list[str] = []
    for target in targets:
        all_violations.extend(audit_file(target))

    if all_violations:
        for v in all_violations:
            print(f"FAIL: {v}")
        return 1

    print(f"PASS: AST zero-float audit clean across {len(targets)} files (0 float literals, 0 float casts, 0 float modules).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
