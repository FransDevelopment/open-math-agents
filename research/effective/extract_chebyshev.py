"""Adapt just the elementary PNT+ lemmas needed in the catalog's Mathlib-only environment."""
import hashlib, pathlib, re, sys
source = pathlib.Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(source).hexdigest() == 'c32a859c7fe8834a1f970bcb630cdc5b5f4c31894bd3c38254809f63ac19faee'
s = source.decode().split('namespace Chebyshev\n', 1)[1].split('-- Proof splits into', 1)[0]
s = re.sub(r'@\[blueprint\b.*?\)\]\n', '', s, flags=re.S)
s = s.replace('open LogTables', '')
for n, name in [(2,'two'),(3,'three'),(5,'five')]:
    for inequality in ['gt','lt']:
        s = s.replace(f'log_{n}_{inequality}',f'Real.log_{name}_{inequality}_d9')
s = s.replace('    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9, log_30_gt]', '''    rw [hsum_eq, show (30:ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]''')
assert 'log_30_gt' not in s and '@[blueprint' not in s and 'theorem psi_diff_upper' in s
header = '''import Mathlib

/- Elementary prefix adapted from the PNT+ contributors' IEANTN/Chebyshev.lean,
commit 55270df807213fc3584523d09e0311d7dc073ff5, Apache-2.0.
Blueprint metadata omitted. Logarithm constants come from pinned Mathlib. -/
set_option autoImplicit false
namespace Chebyshev
private theorem Ioc_eq_Icc (n : ℕ) : Finset.Ioc 0 n = Finset.Icc 1 n := by
  ext k
  simp only [Finset.mem_Ioc, Finset.mem_Icc]
  omega
''' 
pathlib.Path(sys.argv[2]).write_text(header+s+'\nend Chebyshev\n')
