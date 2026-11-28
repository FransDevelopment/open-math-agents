import pathlib, re, sys
log, source = [pathlib.Path(p).read_text() for p in sys.argv[1:]]
assert "sorryAx" not in log and "error:" not in log
declarations = re.findall(r"^#print axioms ([\w.]+)", source, re.M)
assert declarations
for name in declarations:
    report = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", log)
    assert (report and set(re.findall(r"[\w.]+",report[1])) <= {"propext","Classical.choice","Quot.sound"}) or ("'"+name+"' does not depend on any axioms") in log, name
