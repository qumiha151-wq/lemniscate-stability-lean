import LengthGrowth.Smoothing.Absorption

/-! # The differential inequality for a forward immersion -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff
open LengthGrowth LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace LengthGrowth.Smoothing


def slice (c : ForwardImmersion) (t : ℝ) := c.regularPositionAt (le_max_left (0:ℝ) t)
def Q (c : ForwardImmersion) (i : ℕ) (t : ℝ) :=
  c.length t^(2*i+1)*mass (c.position t) c.period i

variable (c : ForwardImmersion) (i : ℕ) {t : ℝ}

theorem slice_eq (ht : 0≤t) : slice c t=c.regularPositionAt ht := by
  unfold slice
  congr 1
  exact max_eq_right ht

theorem Q_eq (ht : 0≤t) : Q c i t=A (slice c t) i := by
  rw [slice_eq c ht,A_eq]
  rfl

theorem Q_zero (t : ℝ) : Q c 0 t=2*c.normalizedProduct t := by
  change c.length t^(2*0+1)*mass (c.position t) c.period 0=
    2*(materialEnergy (c.position t) c.period*c.length t)
  simp only [mass,materialEnergy,jet]
  ring

theorem Q_d (hf : c.IsNormalFEF) (ht : 0<t) :
    HasDerivAt (Q c (i+1)) (balance (slice c t) i / c.length t^4) t := by
  have b := mass_d c.interior (c.interior_isNormalFEF hf) (mem_Ioi.mpr ht) (i+1)
  let g := c.regularPositionAt ht.le
  change HasDerivAt (fun v => mass (c.position v) c.period (i+1)) (massRate g (i+1)) t at b
  apply (((c.length_hasDerivAt_normal hf ht).pow (2*(i+1)+1)).mul b).congr_deriv
  rw [slice_eq c ht.le,balance_eq]
  have e : (c.regularPositionAt ht.le).length=c.length t := rfl
  rw [e,mul_div_cancel_left₀ _ (pow_ne_zero _ (c.length_pos ht.le).ne')]
  rfl

theorem Q_threshold {B : ℝ} (bp : 1≤B) (hf : c.IsNormalFEF) :
    ∃ M : ℝ,1≤M ∧ ∀ t : ℝ,0<t → 2*c.normalizedProduct t≤B → M≤Q c (i+1) t →
      deriv (Q c (i+1)) t ≤ -(Q c (i+3) t)/c.length t^4 := by
  obtain ⟨M,mp,m⟩ := absorption i bp
  refine ⟨M,mp,?_⟩
  intro t ht cap big
  rw [(Q_d c i hf ht).deriv,Q_eq c _ ht.le]
  rw [Q_eq c _ ht.le] at big
  rw [←Q_zero c t,Q_eq c _ ht.le] at cap
  exact div_le_div_of_nonneg_right (m _ cap big) (by positivity)

end LengthGrowth.Smoothing

#print axioms LengthGrowth.Smoothing.Q_threshold
