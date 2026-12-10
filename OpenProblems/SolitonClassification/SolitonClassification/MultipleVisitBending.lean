import SolitonClassification.ReturnArcBending

noncomputable section
open Set MeasureTheory Finset
namespace ClosedSimilarity.LowBending.ClosedFrenetCurve

/-- A point with n distinct visits splits one physical period into n positive
return intervals. The estimate also holds on any such segment of a longer curve. -/
theorem multiple_visit_bending (c : ClosedFrenetCurve) {n : ℕ} (hn : 0<n) (cuts : ℕ→ℝ)
    (order : ∀i<n,cuts i<cuts (i+1)) (visits : ∀i<n,c.curve (cuts (i+1))=c.curve (cuts i)) :
    28*(n:ℝ)^2<(cuts n-cuts 0)*(∫s in cuts 0..cuts n,c.curvature s^2) := by
  let L := fun i=>cuts (i+1)-cuts i
  let B := fun i=>∫s in cuts i..cuts (i+1),c.curvature s^2
  have lp (i : ℕ) (hi : i∈range n) : 0≤L i := sub_nonneg.mpr (order i (mem_range.mp hi)).le
  have bp (i : ℕ) (hi : i∈range n) : 0≤B i :=
    intervalIntegral.integral_nonneg (order i (mem_range.mp hi)).le (fun x _=>sq_nonneg _)
  have root (i : ℕ) (hi : i∈range n) : Real.sqrt 28<Real.sqrt (L i)*Real.sqrt (B i) := by
    rw [←Real.sqrt_mul (lp i hi)]
    exact Real.sqrt_lt_sqrt (by norm_num) (c.return_arc_bending_gt_28 (order i (mem_range.mp hi)) (visits i (mem_range.mp hi)))
  have strict : (∑ i∈range n,Real.sqrt 28)<∑ i∈range n,Real.sqrt (L i)*Real.sqrt (B i) :=
    Finset.sum_lt_sum_of_nonempty (by exact ⟨0,mem_range.mpr hn⟩) root
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at strict
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (range n) (fun i=>Real.sqrt (L i)) (fun i=>Real.sqrt (B i))
  have lsum : (∑ i∈range n, Real.sqrt (L i)^2)=cuts n-cuts 0 := by
    calc
      _ = ∑ i∈range n,L i := sum_congr rfl (fun i hi=>Real.sq_sqrt (lp i hi))
      _ = _ := Finset.sum_range_sub cuts n
  have bsum : (∑ i∈range n, Real.sqrt (B i)^2)=(∫s in cuts 0..cuts n,c.curvature s^2) := by
    calc
      _ = ∑ i∈range n,B i := sum_congr rfl (fun i hi=>Real.sq_sqrt (bp i hi))
      _ = _ := intervalIntegral.sum_integral_adjacent_intervals (fun i _=>(c.curvature_continuous.pow 2).intervalIntegrable ..)
  rw [lsum,bsum] at cs
  have squared := sq_lt_sq' (show -((∑ i∈range n,Real.sqrt (L i)*Real.sqrt (B i)))<
      (n:ℝ)*Real.sqrt 28 by
    have nn : 0≤(n:ℝ)*Real.sqrt 28 := by positivity
    linarith only [strict,nn]) strict
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤28)] at squared
  linarith only [squared,cs]

private theorem balance {x y p q : ℝ} (hx : 0<x) (hy : 0<y)
    (hp : 28<x*p) (hq : 28<y*q) (cap : (x+y)*(p+q)≤36*Real.pi) :
    (9/20)*(x+y)<x := by
  have s : 0<x+y := add_pos hx hy
  have pieces : 28*(x+y)<x*y*(p+q) := by
    nlinarith only [mul_lt_mul_of_pos_right hp hy,mul_lt_mul_of_pos_left hq hx]
  have bound : 28*(x+y)^2<x*y*(36*Real.pi) := by
    nlinarith only [mul_lt_mul_of_pos_right pieces s,
      mul_le_mul_of_nonneg_left cap (mul_pos hx hy).le]
  by_contra! small
  have l : 0≤(9/20)*(x+y)-x := sub_nonneg.mpr small
  have r : 0≤(11/20)*(x+y)-x := by linarith only [small,s]
  have xy : x*y≤(99/400)*(x+y)^2 := by nlinarith only [mul_nonneg l r]
  have pc : (99/400)*(36*Real.pi)<28 := by linarith only [Real.pi_lt_d4]
  nlinarith only [bound,mul_le_mul_of_nonneg_right xy (show 0≤36*Real.pi by positivity),
    mul_lt_mul_of_pos_right pc (sq_pos_of_pos s)]

/-- At a double visit in the least noncircular energy range, both resulting
arcs carry between 45% and 55% of the total length and squared-curvature integral. -/
theorem two_leaf_balance (c : ClosedFrenetCurve) {l z r : ℝ} (lz : l<z) (zr : z<r)
    (first : c.curve z=c.curve l) (second : c.curve r=c.curve z)
    (cap : (r-l)*(∫s in l..r,c.curvature s^2)≤36*Real.pi) :
    (9/20)*(r-l)<z-l ∧ z-l<(11/20)*(r-l) ∧
      (9/20)*(∫s in l..r,c.curvature s^2)<(∫s in l..z,c.curvature s^2) ∧
      (∫s in l..z,c.curvature s^2)<(11/20)*(∫s in l..r,c.curvature s^2) := by
  let x := z-l
  let y := r-z
  let p := ∫s in l..z,c.curvature s^2
  let q := ∫s in z..r,c.curvature s^2
  have hx : 0<x := sub_pos.mpr lz
  have hy : 0<y := sub_pos.mpr zr
  have hp : 28<x*p := c.return_arc_bending_gt_28 lz first
  have hq : 28<y*q := c.return_arc_bending_gt_28 zr second
  have pp : 0<p := pos_of_mul_pos_right (by linarith only [hp] : 0<x*p) hx.le
  have qp : 0<q := pos_of_mul_pos_right (by linarith only [hq] : 0<y*q) hy.le
  have lengths : x+y=r-l := by dsimp [x,y];ring
  have bends : p+q=(∫s in l..r,c.curvature s^2) :=
    intervalIntegral.integral_add_adjacent_intervals ((c.curvature_continuous.pow 2).intervalIntegrable ..)
      ((c.curvature_continuous.pow 2).intervalIntegrable ..)
  rw [←lengths,←bends] at cap ⊢
  have xl := balance hx hy hp hq cap
  have yl := balance hy hx hq hp (by simpa only [add_comm y x,add_comm q p] using cap)
  have pl := balance pp qp (by simpa only [mul_comm] using hp) (by simpa only [mul_comm] using hq)
    (by simpa only [mul_comm] using cap)
  have ql := balance qp pp (by simpa only [mul_comm] using hq) (by simpa only [mul_comm] using hp)
    (by simpa only [mul_comm,add_comm q p,add_comm y x] using cap)
  change _<x ∧ x<_ ∧ _<p ∧ p<_
  exact ⟨xl,by linarith only [yl],pl,by linarith only [ql]⟩

end ClosedSimilarity.LowBending.ClosedFrenetCurve
#print axioms ClosedSimilarity.LowBending.ClosedFrenetCurve.multiple_visit_bending
#print axioms ClosedSimilarity.LowBending.ClosedFrenetCurve.two_leaf_balance
