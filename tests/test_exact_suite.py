"""Pytest suite for ARR-2026-3EXXMXJD119J1R6R v2 (zero-float exact verification)."""
from __future__ import annotations

import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import ast_zero_float_audit
import exact_verify


def test_ast_zero_float_audit() -> None:
    assert ast_zero_float_audit.main() == 0


def test_suite_1_decoupled_core_and_site_split() -> None:
    res = exact_verify.suite_1_decoupled_core_and_site_split()
    assert res["status"] == "PASS"


def test_suite_2_tensorization_defects_and_inhom() -> None:
    res = exact_verify.suite_2_tensorization_defects_and_inhom()
    assert res["status"] == "PASS"


def test_suite_3_free_vs_periodic_boundaries() -> None:
    res = exact_verify.suite_3_free_vs_periodic_boundaries()
    assert res["status"] == "PASS"


def test_suite_4_walsh_magnetization_and_cutoff() -> None:
    res = exact_verify.suite_4_walsh_magnetization_and_cutoff()
    assert res["status"] == "PASS"


def test_suite_5_weyl_additive_stability() -> None:
    res = exact_verify.suite_5_weyl_additive_stability()
    assert res["status"] == "PASS"


def test_suite_6_onsager_duality_and_v1_gate_audit() -> None:
    res = exact_verify.suite_6_onsager_duality_and_v1_gate_audit()
    assert res["status"] == "PASS"


def test_suite_7_five_sharp_counterexamples() -> None:
    res = exact_verify.suite_7_five_sharp_counterexamples()
    assert res["status"] == "PASS"


def test_suite_8_dual_gate_governance() -> None:
    res = exact_verify.suite_8_dual_gate_governance()
    assert res["status"] == "PASS"
