"""Reconcile fresh outputs, without replacing the read-only receipts."""
import hashlib
import json
from pathlib import Path
C=Path(__file__).parent
files=[
 ("Cap76Even", "Cap76Even.py"), ("Cap76EvenIndependent", "Cap76EvenIndependent.py"),
 ("Cap77SplitMark","Cap77SplitMark.py"), ("Cap77Narrow","Cap77Narrow.py"),
 ("Cap77NarrowIndependent","Cap77NarrowIndependent.py"), ("Cap77NarrowBudget","Cap77NarrowBudget.py"),
 ("Cap77NarrowBudgetIndependent","Cap77NarrowBudgetIndependent.py"), ("Cap77NarrowTilt","Cap77NarrowTilt.py"),
 ("Cap77NarrowTiltIndependent","Cap77NarrowTiltIndependent.py"), ("Cap77RowBalance","Cap77RowBalance.py"),
 ("Cap77RowBalanceIndependent","Cap77RowBalanceIndependent.py"), ("Cap77ProductIndependent","Cap77ProductIndependent.py"),
 ("Cap77NarrowBinary","Cap77NarrowBinary.py"), ("Cap77PositiveAudit","Cap77PositiveAudit.py --all"),
 ("Cap77PositiveAuditControls","Cap77PositiveAudit.py --controls"), ("Cap77PositiveAuditShapes","Cap77PositiveAudit.py --shapes 9"),
 ("Cap77PositiveAuditShapeMatch","Cap77PositiveAudit.py --compare-primary-shapes --shapes 9"),
 ("Cap77RetainedChord","Cap77RetainedChord.py"), ("Cap77RetainedChordIndependent","Cap77RetainedChordIndependent.py"),
 ("Cap77WidthPlanes","Cap77WidthPlanes.py"), ("Cap77RebalancedGraphAlgebra","Cap77RebalancedGraphAlgebra.py"),
 ("Cap77Growth","Cap77Growth.py"), ("Cap77MarkedMiss","Cap77MarkedMiss.py"), ("Cap77IntegrationAudit","Cap77IntegrationAudit.py"),
 ("Cap77Coverage","Cap77Coverage.py"), ("cap79_suffix","cap79_suffix.py"), ("cap79_suffix_independent","cap79_suffix_independent.py"),
 ("cap81_triples","cap81_triples.py"), ("cap81_independent","cap81_independent.py"),
 ("cap83_dual","cap83_dual.py"), ("cap85_independent","cap85_independent.py"), ("upper83_count","upper83_count.py"),
 ("next_audit_count","next_audit_count.py"), ("distribution_audit","distribution_audit.py"),
 ("convex_occupancy","convex_occupancy.py")]
records=[]
for stem,command in files:
    data_path=C/"out"/f"{stem}.json"
    fallback=C/"out"/f"{stem}.separate.json"
    if (not data_path.exists() or not data_path.stat().st_size) and fallback.exists():
        data_path=fallback
    baseline=C.parent.parent/"source"/"checks"/f"{stem}.json"
    record=dict(command=f"python3 -B checks/{command}",expected_receipt=f"checks/{stem}.json")
    if data_path.exists() and data_path.stat().st_size:
        data=data_path.read_bytes()
        json.loads(data)
        record.update(result="identical" if baseline.exists() and data==baseline.read_bytes()
                      else "nonidentical" if baseline.exists() else "passed; no retained same-name baseline",
                      sha256=hashlib.sha256(data).hexdigest(),
                      fresh_output=str(data_path.relative_to(C)))
    else:
        record["result"]="pending"
    records.append(record)
print(json.dumps(records,indent=2))
