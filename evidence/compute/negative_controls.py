"""Fresh fork's intentionally invalid inputs for coverage/replay."""
import gzip
import json
from pathlib import Path
import tempfile
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"source"/"checks"))
import Cap77Coverage as c
import Cap77WidthPlanes as w

true = c.CHECKS
def expect_rejection(name, validator):
    try:
        validator()
    except (AssertionError, StopIteration, KeyError) as err:
        return {"mutation":name,"result":"rejected","exception":type(err).__name__}
    raise RuntimeError(f"incorrectly accepted {name}")

def receipt(name, mutate):
    with tempfile.TemporaryDirectory() as d:
        target = Path(d)
        for f in true.glob("*.json"):
            if f.name != name:
                (target/f.name).symlink_to(f)
        data = json.loads((true/name).read_text())
        mutate(data)
        (target/name).write_text(json.dumps(data))
        try:
            c.CHECKS = target
            c.receipts.clear()
            c.coverage()
        finally:
            c.CHECKS = true

with gzip.open(true/"Cap77WidthPlanesData.json.gz","rt") as fp:
    chart=json.load(fp)["one_retained"]

def width_check(chart):
    return w.verify_case("one_retained",chart,76,".07575",".00368919",39)

mutations = [
     ("drop one width leaf", lambda: width_check(chart[:-1])),
     ("append a repeated width leaf", lambda: width_check(chart+[chart[-1]])),
     ("drop binary signature count nine", lambda: receipt("Cap77PositiveAuditShapeMatch.json",lambda a: a.pop("9"))),
     ("drop first required middle singleton band", lambda: receipt("Cap77PositiveAudit.json",lambda a: a["middle"].pop(0))),
     ("round up final first-mark coefficient", lambda: receipt("Cap77NarrowBinary.json",lambda a: a.update(first=".00368920"))),
]
print(json.dumps([expect_rejection(name, validator) for name,validator in mutations],indent=2))
