# Reed’s bound for triangle-free graphs of maximum degree at least 76

For every finite simple triangle-free graph \(G\) of actual maximum degree \(\Delta(G)\ge 76\), the manuscript establishes the ordinary vertex-colouring bound
\(\chi(G)\le \lfloor\Delta(G)/2\rfloor+2\).
This does not settle the full triangle-free conjecture or establish a list-colouring bound at 76.

**Start here:** [Research manuscript (PDF)](paper/Reed-triangle-free-circulation.pdf) · [Certification report (PDF)](paper/Reed-certifications.pdf) · [Reproduction guide](REPRODUCE.md) · [Lean audit status](evidence/lean/status.json)

The manuscript is for research circulation and has not been submitted. The mathematical results were obtained using AI tools only. The hybrid result is not described as an unconditional Lean proof at degree 77.

| Actual maximum degree | What can be checked | Entry point |
| --- | --- | --- |
| 76 | Unconditional Lean theorem: 40 colours at maximum degree at most 76 | [Cap76Even.cap76](source/lean/continuation/Cap76Even.lean) |
| 77 | Hybrid result: the paper and exact computations establish the local comparisons used by a **conditional** Lean endpoint for maximum degree at most 77 | [Cap-77 proof notes](source/Cap77.md), [Cap77PositiveResidual22.cap77OfResidual](source/lean/continuation/Cap77PositiveResidual22.lean), [numerical audit](evidence/compute/COMPUTATIONAL_AUDIT.md) |
| 78 and above | Unconditional Lean assembly using the cap-79, cap-81 and cap-83/upward endpoints | [Audit.reedFrom78](evidence/lean/staged/AuditAssembly.lean) and [printed Lean types and axioms](evidence/lean/staged/assembly.log) |

The two residual families at cap 77 cover 143 **degree/singleton-count pairs**; each pair quantifies over admissible list incidence patterns, not one example. The Lean result checks the implication from those hypotheses. The analytic reductions and independent exact numerical replays supply them outside Lean. No graph-order bound is imposed.

## Repository layout

- [paper/](paper): circulated PDF and its LaTeX source; certification report and its LaTeX source.
- [source/](source): focused subset of the audited source snapshot, including the 95 local Lean dependencies of the named endpoints, numerical verification drivers, and selected technical notes.
- [evidence/](evidence): adversarial math review, independent numerical audit and receipts, exact Lean theorem types, provenance, and recorded replay results.
- [Release v1.0-circulation](https://github.com/gaelmeloux/reed-triangle-free-76/releases/tag/v1.0-circulation): compressed proof-term exports. The **retained cap-77 export**, independently accepted by three checkers, is distinct from the **staged aggregate export**, whose independent replay stopped without a verdict. Neither discharges the cap-77 residual hypotheses.

## Citation

Gaël Meloux. *Reed’s bound for triangle-free graphs of maximum degree at least 76*. Revision 2, manuscript for specialist circulation, 2 December 2026. Cite the [release tag](https://github.com/gaelmeloux/reed-triangle-free-76/releases/tag/v1.0-circulation) for this reproducibility snapshot. The manuscript’s bibliography credits the underlying literature, including [Kang and Rosenfeld (2025)](https://doi.org/10.37236/12703) and [Hurley and Pirot (2023)](https://doi.org/10.1145/3564246.3585242).
