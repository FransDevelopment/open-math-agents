#!/usr/bin/env bash
set -euo pipefail
repo=$PWD
src=$repo/research/dusart
scratch=$RUNNER_TEMP/dusart
mkdir -p "$scratch"
python3 "$src/make_dusart_prime_modulus.py" "$scratch/modulus" 88000
python3 "$src/make_dusart_certificate.py" "$scratch/windows" 7713133854
sha256sum "$scratch/modulus" "$scratch/windows"
tools/check.sh reductions/oeis-a182749.R1.lean "$scratch/verdict.json"
cd "$OMA_FC"
lake build OMAReductions.R_oeis_a182749_R1
cat "$src/DusartPrimeCert.header" "$scratch/modulus" > DusartPrimeCert.lean
{ echo 'import DusartPrimeCert'; cat "$src/DusartFinite.header" "$scratch/windows"; } > DusartFinite.lean
cp "$repo/research/DusartAnalytic.lean" .
{ echo 'import DusartFinite'; echo 'import DusartAnalytic'; echo 'import OMAReductions.R_oeis_a182749_R1'; cat "$src/DusartAssembly.tail"; } > DusartAssembly.lean
for mod in DusartAnalytic DusartPrimeCert DusartFinite DusartAssembly; do
  echo "Checking $mod"
  lake env lean -DmaxErrors=4 -DmaxRecDepth=65536 -DmaxHeartbeats=4000000 -o ".lake/build/lib/lean/$mod.olean" "$mod.lean" | tee "$scratch/$mod.log"
  python3 - "$scratch/$mod.log" <<'PYTHON'
import pathlib,re,sys
text=pathlib.Path(sys.argv[1]).read_text()
reports=re.findall(r"depends on axioms:\s*\[([^\]]*)\]",text,re.S)
assert reports and "warning:" not in text and "sorry" not in text
for report in reports:
    assert set(re.findall(r"[\w.]+",report)) <= {"propext","Classical.choice","Quot.sound"},report
PYTHON
done
