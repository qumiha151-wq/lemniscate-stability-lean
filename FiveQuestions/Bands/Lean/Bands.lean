module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-! Identities for the rescaled support system and counting the preimages
of the absolute turn. The shape bounds are hypotheses in the counting lemmas. -/
public noncomputable section
namespace FiveQuestions.Bands
open Set

section Support
variable {u v H J : ℝ → ℝ} {x l b : ℝ}

theorem force_balance
    (hu : HasDerivAt u (v x) x)
    (hv : HasDerivAt v (l * H x - u x ^ 3 / 2) x)
    (hH : HasDerivAt H (u x * J x - b) x)
    (hJ : HasDerivAt J (l - u x * H x) x) :
    HasDerivAt (fun y => v y * H y - u y * u y * J y * (1/2) + b * u y)
      (l * (H x ^ 2 - u x ^ 2 / 2)) x := by
  have he := ((hv.mul hH).sub (((hu.mul hu).mul hJ).mul_const (1/2))).add (hu.const_mul b)
  rw [show l * (H x ^ 2 - u x ^ 2 / 2) =
      ((l * H x - u x ^ 3 / 2) * H x + v x * (u x * J x - b)) -
      ((v x * u x + u x * v x) * J x + (u x * u x) * (l - u x * H x)) * (1/2) +
      b * v x by ring]
  exact he

theorem stress_balance
    (hu : HasDerivAt u (v x) x)
    (hv : HasDerivAt v (l * H x - u x ^ 3 / 2) x) :
    HasDerivAt (fun y => v y * v y * (1/2) + (u y * u y) * (u y * u y) * (1/8))
      (l * v x * H x) x := by
  have h2 := hu.mul hu
  have he := ((hv.mul hv).mul_const (1/2)).add ((h2.mul h2).mul_const (1/8))
  rw [show l * v x * H x =
      ((l * H x - u x ^ 3 / 2) * v x + v x * (l * H x - u x ^ 3 / 2)) * (1/2) +
      ((v x * u x + u x * v x) * (u x * u x) +
       (u x * u x) * (v x * u x + u x * v x)) * (1/8) by ring]
  exact he

theorem half_return {a z r : ℝ}
    (ha : a ≠ 0) (h : -(a^2/2)*z = l*r) (hr : r = 0) : z = 0 := by
  have hz : a^2 * z = 0 := by rw [hr] at h; linarith
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ ha)

theorem average_bound {μ t j d : ℝ}
    (hμ : 0 ≤ μ) (hEst : t ≤ μ * (d^2*(μ/2-l^2)/16 + j^2))
    (hmean : j^2 ≤ (l*d/8)^2) (hE : d^2 * μ ≤ 160) :
    t ≤ 5*μ := by
  refine hEst.trans ?_
  rw [mul_comm 5]
  apply mul_le_mul_of_nonneg_left _ hμ
  nlinarith [sq_nonneg (d*l)]

theorem oscillation_bound {a d j μ : ℝ}
    (hj : j^2 ≤ (l*d/8)^2) (hD : a^2 ≤ d^2*(μ/2-l^2)/4) (hE : d^2*μ ≤ 160) :
    (a+j)^2 ≤ 17*160/128 := by
  nlinarith [sq_nonneg (a-16*j)]

theorem exchange_stationary {e f : ℝ → ℝ} {p r : ℝ}
    (he : HasDerivAt e p x) (hf : HasDerivAt f r x)
    (hfix : f x = x) (hid : e ∘ f = e) (hr : r ≠ 1) : p = 0 := by
  have h2 : HasDerivAt e p (f x) := hfix.symm ▸ he
  have h3 := h2.comp x hf
  rw [hid] at h3
  have hd := h3.unique he
  exact (mul_eq_zero.mp (show p * (r-1) = 0 by linarith)).resolve_right (sub_ne_zero.mpr hr)

end Support

structure TurnPeak (a c b : ℝ) (f : ℝ → ℝ) : Prop where
  ac : a < c
  cb : c < b
  left_zero : f a = 0
  right_zero : f b = 0
  left : StrictMonoOn f (Icc a c)
  right : StrictAntiOn f (Icc c b)
  cl : ContinuousOn f (Icc a c)
  cr : ContinuousOn f (Icc c b)

variable {a c b r : ℝ} {f : ℝ → ℝ}

theorem two_fibres (h : TurnPeak a c b f) (hr : r ∈ Ioo 0 (f c)) :
    ∃ x ∈ Ioo a c, ∃ y ∈ Ioo c b,
      x < y ∧ ∀ z, (z ∈ Ioc a b ∧ f z = r) ↔ (z = x ∨ z = y) := by
  obtain ⟨x,hx,he⟩ := intermediate_value_Ioo h.ac.le h.cl
    (show r ∈ Ioo (f a) (f c) by rw [h.left_zero]; exact hr)
  obtain ⟨y,hy,hf⟩ := intermediate_value_Ioo' h.cb.le h.cr
    (show r ∈ Ioo (f b) (f c) by rw [h.right_zero]; exact hr)
  refine ⟨x,hx,y,hy,hx.2.trans hy.1,fun z => ?_⟩
  constructor
  · rintro ⟨hz,hg⟩
    rcases le_total z c with hzc|hzc
    · exact Or.inl (h.left.injOn ⟨hz.1.le,hzc⟩ ⟨hx.1.le,hx.2.le⟩ (hg.trans he.symm))
    · exact Or.inr (h.right.injOn ⟨hzc,hz.2⟩ ⟨hy.1.le,hy.2.le⟩ (hg.trans hf.symm))
  · rintro (rfl|rfl)
    · exact ⟨⟨hx.1,(hx.2.trans h.cb).le⟩,he⟩
    · exact ⟨⟨h.ac.trans hy.1,hy.2.le⟩,hf⟩

theorem peak_only (h : TurnPeak a c b f) {z : ℝ} (hz : z ∈ Ioc a b) (hr : f c ≤ f z) :
    z = c := by
  rcases lt_trichotomy z c with ht|ht|ht
  · exact False.elim ((h.left ⟨hz.1.le,ht.le⟩ ⟨h.ac.le,le_rfl⟩ ht).not_ge hr)
  · exact ht
  · exact False.elim ((h.right ⟨le_rfl,h.cb.le⟩ ⟨ht.le,hz.2⟩ ht).not_ge hr)

theorem zero_only (h : TurnPeak a c b f) {z : ℝ} (hz : z ∈ Ioc a b) (h0 : f z = 0) :
    z = b := by
  rcases le_total z c with hl|hr
  · exact False.elim ((h.left ⟨le_rfl,h.ac.le⟩ ⟨hz.1.le,hl⟩ hz.1).ne (h.left_zero.trans h0.symm))
  · by_contra hne
    exact (h.right ⟨hr,hz.2⟩ ⟨h.cb.le,le_rfl⟩ (lt_of_le_of_ne hz.2 hne)).ne (h.right_zero.trans h0.symm)

theorem single_fibre (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hm : StrictAntiOn f (Icc a b)) :
    (∃! x, x ∈ Icc a b ∧ f x = r) ↔ r ∈ Icc (f b) (f a) := by
  constructor
  · rintro ⟨x,⟨hx,rfl⟩,_⟩
    exact ⟨hm.antitoneOn hx ⟨hab,le_rfl⟩ hx.2,hm.antitoneOn ⟨le_rfl,hab⟩ hx hx.1⟩
  · intro hr
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc' hab hf hr
    exact ⟨x,⟨hx,he⟩,fun _ hy => hm.injOn hy.1 hx (hy.2.trans he.symm)⟩

theorem strict_lattice_gap {u q e : ℝ} (hu : u = q^2*e)
    (hq : 2 ≤ q) (he : 16*3.14 < e) : 160 < u := by
  have hq2 : 4 ≤ q^2 := by nlinarith
  nlinarith [mul_pos (sub_pos.mpr he) (show 0 < q^2 by linarith)]

#print axioms force_balance
#print axioms stress_balance
#print axioms half_return
#print axioms average_bound
#print axioms oscillation_bound
#print axioms exchange_stationary
#print axioms two_fibres
#print axioms peak_only
#print axioms zero_only
#print axioms single_fibre
#print axioms strict_lattice_gap
end FiveQuestions.Bands
