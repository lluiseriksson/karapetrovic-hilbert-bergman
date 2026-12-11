"""
test_m19_cert.py
Pytest suite with strict AST zero-float audit + full pure-integer interval-arithmetic
certification for Mission #19 (Karapetrovic's Conjecture).
"""
import ast
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify_m19_zero_float as cert


def test_ast_strict_zero_float():
    """Verify verify_m19_zero_float.py contains ZERO float literals, ZERO true-division (/),
    ZERO float() calls, and ZERO floating-point library imports."""
    src_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "verify_m19_zero_float.py")
    with open(src_path, "r", encoding="utf-8") as f:
        tree = ast.parse(f.read(), filename=src_path)

    banned_modules = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "statistics"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal {node.value!r} found at line {node.lineno}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise AssertionError(f"True-division operator '/' found at line {node.lineno}")
        if isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            raise AssertionError(f"True-division augmented assign '/=' found at line {node.lineno}")
        if isinstance(node, ast.Name) and node.id == "float":
            raise AssertionError(f"Reference to float built-in found at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                assert root not in banned_modules, f"Banned import {alias.name} at line {node.lineno}"
        if isinstance(node, ast.ImportFrom) and node.module:
            root = node.module.split(".")[0]
            assert root not in banned_modules, f"Banned import from {node.module} at line {node.lineno}"


def test_full_zero_float_certification():
    """Run all 4 pure-integer outward-rounded certifications (Theorem 2 [0, 5],
    Theorem 3 margin, Theorem 4 finite witness Psi_{9.5, 7}(0) > 0, and lambda_c brackets)."""
    rep = cert.run_all_certifications(workers=4)
    assert rep["primitives_ok"] is True
    assert rep["thm3_margin_ok"] is True
    assert rep["lambda_c_brackets_ok"] is True
    assert rep["thm4_witness_7_9p5"]["ok"] is True
    assert rep["thm4_witness_7_9p5"]["margin_lo_scaled"] > 0
    assert rep["thm2_cover_0_to_5"]["ok"] is True
    assert rep["thm2_cover_0_to_5"]["total_boxes"] > 0
