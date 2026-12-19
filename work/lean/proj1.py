from pathlib import Path
f=Path('Projection.lean')
s=f.read_text().replace('· simp [states, total, total_map]\n','· have ne : ∀ i : Fin d, (0 : Fin (d+1)) ≠ i.succ := fun i => Ne.symm i.succ_ne_zero\n        simp [states, total, total_map, ne]\n')
s=s.replace('[states, total, total_map, ih]','[states, total, total_map, Fin.succ_ne_zero, ih]')
s=s.replace('Option.map_some,', "Option.map_some',")
s=s.replace('rw [if_pos he, ← E.once a]', 'rw [if_pos he]\n      refine Eq.trans ?_ (E.once a)')
s=s.replace('rw [if_pos hy, ← E.once (r y)]', 'rw [if_pos hy]\n      refine Eq.trans ?_ (E.once (r y))')
for a in ('he','hy'):
 s=s.replace(f'rw [if_neg {a}, ← total_zero E.all]',f'rw [if_neg {a}]\n      refine Eq.trans ?_ (total_zero E.all)')
for a in ('cap_add','future_commutes'):
 s=s.replace('theorem '+a,'omit [DecidableEq S] in\ntheorem '+a)
s=s[:s.index('  have h := congrFun')] + s[s.index('  induction ys with',s.index('  have h := congrFun')):]
f.write_text(s)
