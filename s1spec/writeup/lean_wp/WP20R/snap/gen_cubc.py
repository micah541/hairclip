"""WP20R: generate the CubC instances of the seven cf regions and their sign lemmas (from E02Signs order)."""
keys=['012','021','022','030','031','032','102','111','112','120','121','122','201','202','210','211','212','300','301','302']
def proj(n,total=149):
    s='hs'
    for _ in range(n): s+='.2'
    if n<total-1: s+='.1'
    return s
out=[]
for r in range(7):
    out.append(f"/-- The coefficients of region {r} (`CF{r}_*`). -/")
    out.append(f"def cubC{r} (C : E02C) : CubC := ⟨"+", ".join(f"C.CF{r}_{k}" for k in keys)+"⟩")
    out.append("")
for r in range(7):
    out.append(f"theorem cubC{r}_nonneg {{C : E02C}} (hs : E02Signs C) : (cubC{r} C).Nonneg :=")
    out.append("  ⟨"+", ".join(proj(9+20*r+i) for i in range(20))+"⟩")
    out.append("")
for r in range(7):
    out.append(f"theorem cfSum{r}_eq (C : E02C) (h0 h1 h2 : ℝ) : cfSum{r} C h0 h1 h2 = cfGen (cubC{r} C) h0 h1 h2 := rfl")
    out.append(f"theorem cubReg{r}_eq (C : E02C) (N : EINorms) (s : Fin 3 → ℝ) :")
    out.append(f"    cubReg{r} C N s = cubGen (cubC{r} C) N.A N.W1 N.B (s 0) (s 1) := by")
    out.append(f"  simp only [cubReg{r}, cubGen, cubC{r}]")
    out.append("")
print("\n".join(out))
