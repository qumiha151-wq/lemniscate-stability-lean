import Migration.Carrier.Damped.ConstantInverse

/-! # Uniform spectral decay of a smooth multiplier strictly between zero and one -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Damped

section
open Evolution Frequency LongPeriod CellFourier Wiener Reconstruction Comparison
variable {a b d L ξ t r H M K : ℝ} {N m : ℤ} {i j k : ℕ}
variable {p q : ℤ → Paths a b} {f g u v : Wiener.Field a b}

open Release
variable {S σ : ℝ} {β : Site → ℝ} {B : Site → ℂ}

def cpx (β : Site → ℝ) : Site → ℂ := fun q => (β q:ℂ)

def compactTime (k : ℕ) := ((k:ℝ)+1)⁻¹
def permitted (S : ℝ) (β : Site → ℝ) : Prop :=
  ∀ q : Site, q.1 ∈ Icc 0 S → β q ∈ Ioo (0:ℝ) 1

theorem compact_time_range (k : ℕ) : compactTime k ∈ Ioc (0:ℝ) 1 :=
  ⟨by unfold compactTime; positivity,
    inv_le_one_of_one_le₀ (by simp)⟩

theorem power_formula (p : σ ∈ Ioo (0:ℝ) 1) (k : ℕ) :
    (σ:ℂ)^k = (compactTime k : ℂ) * (Release.rem (compactTime k,-log σ):ℂ) := by
  have t : 0 < -log σ := neg_pos.mpr (Real.log_neg p.1 p.2)
  rw [← Complex.ofReal_mul,← Release.damp_factor _ t,
    Release.damp_eq t (compact_time_range k).1]
  have e : -log σ * (1-(compactTime k)⁻¹) = (k:ℝ)*log σ := by
    rw [compactTime,inv_inv]; ring
  rw [e,exp_nat_mul,Real.exp_log p.1,Complex.ofReal_pow]

def quotient (β : Site → ℝ) (p : (ℝ × ℝ) × ℝ × ℝ) : ℂ :=
  Release.rem (p.1.2,-log (β (p.1.1,p.2)))

theorem smooth_powers (h : Smooth β) (p : permitted S β) :
    Release.Family (Icc 0 S ×ˢ Icc (0:ℝ) 1) (quotient β) := by
  constructor
  · intro w m y x
    have u := p (w.1,y,x) m.1
    have v : 0 < -log (β (w.1,y,x)) := neg_pos.mpr (Real.log_neg u.1 u.2)
    have d : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℝ × ℝ => β (q.1.1,q.2)) (w,y,x) :=
      (h.regular _ m.1.1).comp _ (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp (w,y,x)
      ((Release.rem_smooth w.2 v).comp (w,y,x)
        (f:=fun q : (ℝ × ℝ) × ℝ × ℝ => (q.1.2,-log (β (q.1.1,q.2)))) (contDiffAt_fst.snd.prodMk ((d.log u.1.ne').neg)))
  · intro w _ y x
    have e : β (w.1,y+2*π,x) = β (w.1,y,x) := by simpa [fy] using h.slow (w.1,y,x)
    simp only [quotient,e]
  intro w _ y x
  have e : β (w.1,y,x+2*π) = β (w.1,y,x) := by simpa [fx] using h.fast (w.1,y,x)
  simp only [quotient,e]

end

/-! ## Uniform decay of powers on all long-period cylinders -/

section
open Evolution Frequency LongPeriod CellFourier Wiener Reconstruction Comparison
variable {a b d L ξ t r H M K : ℝ} {N m : ℤ} {i j k : ℕ}
variable {p q : ℤ → Paths a b} {f g u v : Wiener.Field a b}

open Release
variable {S σ : ℝ} {β : Site → ℝ} {B : Site → ℂ}


variable (h : Smooth β) (e : permitted S β)

def material (β : Site → ℝ) (N : ℤ) : Wiener.Field a b :=
  Comparison.readAt (cpx β) N

include h e
theorem power_bound (j : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ (k : ℕ) {a b : ℝ}, Icc a b ⊆ Icc 0 S → ∀ {N : ℤ}, 0 < N →
      Cap N j ((material (a:=a) (b:=b) β N)^k) (compactTime k*C) := by
  obtain ⟨C,l,t⟩ := (smooth_powers h e).uniform (isCompact_Icc.prod isCompact_Icc) j
  refine ⟨C,l,?_⟩
  intro k a b m N n
  have p := compact_time_range k
  let path : C(Icc a b,↥(Icc 0 S ×ˢ Icc (0:ℝ) 1)) :=
    ⟨fun y => ⟨(y,compactTime k),m y.property,p.1.le,p.2⟩,
      (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩
  let g (t x : ℝ) := quotient β ((t,compactTime k),(N:ℝ)⁻¹*x,x)
  obtain ⟨z,w⟩ := t path n g (fun _ _ => rfl)
  have u := (Wiener.Bound.expansion w).smul (compactTime k:ℂ)
  rw [Complex.norm_of_nonneg p.1.le] at u
  have f : (material (a:=a) (b:=b) β N)^k =
      (compactTime k : ℂ) • (fun y : Cylinder a b => g y.1 y.2) := by
    funext y
    exact power_formula (e (observe N y.1 y.2) (m y.1.property)) k
  rwa [f]

theorem small_power (j : ℕ) {δ : ℝ} (w : 0 < δ) :
    ∃ k : ℕ, 0 < k ∧ ∀ {a b : ℝ}, Icc a b ⊆ Icc 0 S → ∀ {N : ℤ}, 0 < N →
      Cap N j ((material (a:=a) (b:=b) β N)^k) δ := by
  obtain ⟨C,l,u⟩ := power_bound h e j
  obtain ⟨k,p⟩ := exists_nat_gt (C/δ)
  have t := (div_lt_iff₀ w).mp p
  have m : 0 < (k:ℝ) := (div_nonneg l w.le).trans_lt p
  refine ⟨k,by exact_mod_cast m,?_⟩
  intro a b v N n
  exact (u k v n).enlarge ((inv_mul_le_iff₀ (by positivity : 0 < (k:ℝ)+1)).mpr (by linarith))

end

end Damped

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Damped.power_formula
#print axioms MigrationGeometry.Carrier.Damped.smooth_powers
#print axioms MigrationGeometry.Carrier.Damped.power_bound
#print axioms MigrationGeometry.Carrier.Damped.small_power
