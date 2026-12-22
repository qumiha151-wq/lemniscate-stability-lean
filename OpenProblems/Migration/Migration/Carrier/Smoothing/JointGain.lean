import Migration.Carrier.Smoothing.SpatialPrimitives

/-! # Raising joint regularity by differentiating the time integral -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Smoothing

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

open ArcGauge
variable {i j : ℕ}


open Departure
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : ℝ → ℝ → E} {u : ℝ → ℝ → F} {z : Parameters}

variable {P Q U W : Parameters → E}

omit [NormedSpace ℝ E] in
theorem restricted_rows (c : ContinuousOn P (strip a b))
    {q : ℝ → ℝ} (v : Continuous q) (m : ∀ s, q s ∈ Ioo a b) :
    Continuous (fun y : ℝ × ℝ => P (y.1,q y.2)) :=
  c.comp_continuous (continuous_fst.prodMk (v.comp continuous_snd))
    (fun _ => ⟨mem_univ _,m _⟩)

/-- Differentiate the time integral once in space, then use the fundamental
theorem of calculus again. No mixed derivative is used as input. -/
theorem exchange [CompleteSpace E]
    (d : Strip.Across (strip a b) P U)
    (f : Strip.Along (strip a b) P Q)
    (g : Strip.Along (strip a b) U W)
    (c : ContinuousOn U (strip a b)) (w : ContinuousOn W (strip a b)) :
    Strip.Across (strip a b) Q W := by
  intro z p
  obtain ⟨l,r,q,L,R,k,m,e⟩ := local_time p.2
  have b₀ (s : ℝ) (h : s ∈ Icc l r) : s ∈ Ioo a b := e s h ▸ m s
  have l₀ := b₀ l (left_mem_Icc.mpr (L.trans R).le)
  let F (y : ℝ × ℝ) := U (y.1,q y.2)
  let G (y : ℝ × ℝ) := W (y.1,q y.2)
  have v : Continuous F := restricted_rows c k.continuous m
  have j₀ : Continuous G := restricted_rows w k.continuous m
  have D (x s : ℝ) : HasDerivAt (fun y => F (y,s)) (G (x,s)) x :=
    g (x,q s) ⟨mem_univ _,m s⟩
  have a₀ (s) (h : s ∈ Icc l r) (x) :
      P (x,s) = (∫ y in l..s, F (x,y)) + P (x,l) := by
    have y (t) (u : t ∈ uIcc l s) : HasDerivAt (fun y => P (x,y)) (F (x,t)) t := by
      rw [uIcc_of_le h.1] at u
      have r₀ := Icc_subset_Icc le_rfl h.2 u
      change HasDerivAt _ (U (x,q t)) _
      rw [e t r₀]
      exact d (x,t) ⟨mem_univ _,b₀ _ r₀⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt y
      ((v.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _),sub_add_cancel]
  have a₁ (s) (h : s ∈ Icc l r) :
      Q (z.1,s) = (∫ y in l..s, G (z.1,y)) + Q (z.1,l) := by
    apply (f (z.1,s) ⟨mem_univ _,b₀ s h⟩).unique
    apply ((fixed_deriv v j₀ D l s z.1).add
      (f (z.1,l) ⟨mem_univ _,l₀⟩)).congr_of_eventuallyEq
    exact Eventually.of_forall (a₀ s h)
  have y₀ : Continuous (fun t => G (z.1,t)) :=
    j₀.comp (continuous_const.prodMk continuous_id)
  have e₀ : G (z.1,z.2) = W z := by
    change W (z.1,q z.2) = _
    rw [e _ ⟨L.le,R.le⟩]
  apply ((((y₀.integral_hasStrictDerivAt l z.2).hasDerivAt).add_const
    (Q (z.1,l))).congr_deriv e₀).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds L R] with s i using a₁ s i

end

/-! ## Starting and iterating a regularity argument on an open strip -/

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

open ArcGauge
variable {i j : ℕ}


open Departure
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : ℝ → ℝ → E} {u : ℝ → ℝ → F} {z : Parameters}

theorem Rows.gain [CompleteSpace E] (h : Rows a b j f) (v : Rows a b j g)
    (k : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => f s x) (g t x) t) :
    Rows a b (j+1) f := by
  apply h.layer.gain v.layer open_strip
  intro i
  induction i with
  | zero => exact fun z p => k _ p.2 z.1
  | succ i ih =>
    exact exchange ih (h.layer.next i) (v.layer.next i)
      (v.layer.smooth i).continuousOn (v.layer.smooth (i+1)).continuousOn

theorem Rows.finish (h : ∀ j, Rows a b j f) (w : t ∈ Ioo a b) (x : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry f) (t,x) := by
  apply contDiffAt_infty.mpr
  intro j
  exact ((h j).joint w x).comp (f:=fun y : ℝ × ℝ => (y.2,y.1)) (t,x)
    (contDiffAt_snd.prodMk contDiffAt_fst)

omit [NormedSpace ℝ E] in
theorem rows_cont (h : Continuous (family a b f)) :
    ContinuousOn (rowsOf f) (strip a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact h.comp (f:=fun z : strip a b =>
    ((⟨z.val.2,Ioo_subset_Icc_self z.property.2⟩ : Icc a b),z.val.1))
    (((continuous_snd.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_fst.comp continuous_subtype_val))

theorem start_rows (h : ∀ c, a < c → c ≤ b → ∀ j, Slab c b j f) :
    Rows a b 0 f := by
  let d (i : ℕ) (z : Parameters) := iteratedDeriv i (f z.2) z.1
  have v (i : ℕ) : ContDiffOn ℝ (0:ℕ) (d i) (strip a b) := by
    rw [Nat.cast_zero,contDiffOn_zero]
    intro z p
    obtain ⟨r,u,w⟩ := exists_between p.2.1
    have e := h r u (w.trans p.2.2).le i
    exact ((rows_cont (e.joint _ le_rfl)).continuousAt
      (open_strip.mem_nhds (show z ∈ strip r b from ⟨mem_univ _,w,p.2.2⟩))).continuousWithinAt
  have e (i : ℕ) : Strip.Along (strip a b) (d i) (d (i+1)) := by
    intro z p
    have w := (h _ p.2.1 p.2.2.le (i+1)).slices _ (left_mem_Icc.mpr p.2.2.le)
    have t := w.differentiable_iteratedDeriv i (by exact_mod_cast Nat.lt_succ_self i) z.1
    change HasDerivAt (iteratedDeriv i (f z.2)) (iteratedDeriv (i+1) (f z.2) z.1) z.1
    rw [iteratedDeriv_succ]
    exact t.hasDerivAt
  apply (Strip.from_rows open_strip d v e).congr open_strip
  intro z _
  simp only [d,rowsOf,iteratedDeriv_zero]

theorem flow_rows (d : EqualFlow a b κ X) : Rows a b 0 X :=
  start_rows (fun _ p q => spatial_gain d p q)

end

end Smoothing

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Smoothing.exchange
#print axioms MigrationGeometry.Carrier.Smoothing.Rows.gain
#print axioms MigrationGeometry.Carrier.Smoothing.flow_rows
#print axioms MigrationGeometry.Carrier.Smoothing.Rows.finish
