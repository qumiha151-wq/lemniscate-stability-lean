import LengthGrowth.ActualFlow.ReadWeak
import LengthGrowth.ActualFlow.ReadGap

/-! Addition of smooth spatial profiles to a weak slice. The first
three derivatives have continuous representatives in the open interval.
Only a single point of differentiability of the third representative is
needed for the fourth-order identity. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 800000

namespace ReadSlice

variable {L m x : ℝ} {J : Fin 5 → ℝ → ℝ} {f g : ℝ → ℝ}

theorem add_jet (h : ReadSlice L J) (hx : x ∈ Ioo 0 L)
    (hd : HasDerivAt (J 3) (J 4 x) x) (hf : ContDiff ℝ 4 f) (i : Fin 5) :
    iteratedDeriv i.val (f + J 0) x = iteratedDeriv i.val f x + J i x := by
  have c₁ : ContDiff ℝ 3 (deriv f) := hf.deriv'
  have c₂ : ContDiff ℝ 2 (deriv (deriv f)) := c₁.deriv'
  have c₃ : ContDiff ℝ 1 (deriv (deriv (deriv f))) := c₂.deriv'
  have h₁ : deriv (f + J 0) = deriv f + J 1 := funext fun r =>
    (((hf.differentiable (by norm_num)) r).hasDerivAt.add (h.d₀ r)).deriv
  have h₂ : EqOn (deriv (deriv (f + J 0))) (deriv (deriv f) + J 2) (Ioo 0 L) := by
    rw [h₁]
    exact fun r hr => (((c₁.differentiable (by norm_num)) r).hasDerivAt.add (h.d₁ r hr)).deriv
  have h₃ : EqOn (deriv (deriv (deriv (f + J 0))))
      (deriv (deriv (deriv f)) + J 3) (Ioo 0 L) := by
    intro r hr
    have he : deriv (deriv (f + J 0)) =ᶠ[𝓝 r] deriv (deriv f) + J 2 := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with y hy using h₂ hy
    rw [he.deriv_eq]
    exact (((c₂.differentiable (by norm_num)) r).hasDerivAt.add (h.d₂ r)).deriv
  have h₄ : deriv (deriv (deriv (deriv (f + J 0)))) x =
      deriv (deriv (deriv (deriv f))) x + J 4 x := by
    have he : deriv (deriv (deriv (f + J 0))) =ᶠ[𝓝 x] deriv (deriv (deriv f)) + J 3 := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using h₃ hy
    rw [he.deriv_eq]
    exact (((c₃.differentiable one_ne_zero) x).hasDerivAt.add hd).deriv
  fin_cases i
  · change iteratedDeriv 0 (f + J 0) x = iteratedDeriv 0 f x + J 0 x
    rw [iteratedDeriv_zero,iteratedDeriv_zero,Pi.add_apply]
  · change iteratedDeriv 1 (f + J 0) x = iteratedDeriv 1 f x + J 1 x
    simp only [iteratedDeriv_succ,iteratedDeriv_zero]
    exact congrFun h₁ x
  · change iteratedDeriv 2 (f + J 0) x = iteratedDeriv 2 f x + J 2 x
    simp only [iteratedDeriv_succ,iteratedDeriv_zero]
    exact h₂ hx
  · change iteratedDeriv 3 (f + J 0) x = iteratedDeriv 3 f x + J 3 x
    simp only [iteratedDeriv_succ,iteratedDeriv_zero]
    exact h₃ hx
  · change iteratedDeriv 4 (f + J 0) x = iteratedDeriv 4 f x + J 4 x
    simp only [iteratedDeriv_succ,iteratedDeriv_zero]
    exact h₄

theorem physical_jet (h : ReadSlice L J) (hx : x ∈ Ioo 0 L)
    (hd : HasDerivAt (J 3) (J 4 x) x) (hm : 0 < m)
    (hf : ContDiff ℝ 4 f) (i : Fin 5) :
    iteratedDeriv i.val (f + physical m (J 0)) (m*x) =
      iteratedDeriv i.val f (m*x) + m⁻¹ ^ i.val * J i x := by
  let p (r : ℝ) := f (m*r)
  have hp : ContDiff ℝ 4 p := hf.comp (contDiff_const.mul contDiff_id)
  have he : physical m p = f := by
    funext y
    change f (m*(y/m)) = f y
    rw [mul_div_cancel₀ _ hm.ne']
  have hs : physical m (p + J 0) = f + physical m (J 0) := by
    rw [← he]
    rfl
  rw [← hs,physical_deriv_any hm, h.add_jet hx hd hp, mul_add]
  have hu := physical_deriv_any hm p i.val x
  rw [he] at hu
  rw [hu]

theorem physical_add (h : ReadSlice L J) (hx : x ∈ Ioo 0 L)
    (hd : HasDerivAt (J 3) (J 4 x) x) (hm : 0 < m)
    (hf : ContDiff ℝ 4 f) (n : ℕ) (hn : n ≤ 4) :
    iteratedDeriv n (f + physical m (J 0)) (m*x) =
      iteratedDeriv n f (m*x) + iteratedDeriv n (physical m (J 0)) (m*x) := by
  let i : Fin 5 := ⟨n,by omega⟩
  have hu := h.physical_jet hx hd hm (f := fun _ : ℝ => 0) contDiff_const i
  rw [show (fun _ : ℝ => (0:ℝ)) + physical m (J 0) = physical m (J 0) from zero_add _,
    iteratedDeriv_const,ite_self,zero_add] at hu
  change iteratedDeriv i.val (f + physical m (J 0)) (m*x) =
    iteratedDeriv i.val f (m*x) + iteratedDeriv i.val (physical m (J 0)) (m*x)
  rw [h.physical_jet hx hd hm hf,hu]

theorem physical_split (h : ReadSlice L J) (hx : x ∈ Ioo 0 L)
    (hd : HasDerivAt (J 3) (J 4 x) x) (hm : 0 < m)
    (hf : ContDiff ℝ 4 f) (hg : ContDiff ℝ 4 g) (n : ℕ) (hn : n ≤ 4) :
    iteratedDeriv n (f + (g + physical m (J 0))) (m*x) =
      iteratedDeriv n f (m*x) + iteratedDeriv n (g + physical m (J 0)) (m*x) := by
  have hf' : ContDiff ℝ n f := hf.of_le (by exact_mod_cast hn)
  have hg' : ContDiff ℝ n g := hg.of_le (by exact_mod_cast hn)
  have hfg : ContDiff ℝ 4 (f+g) := hf.add hg
  rw [← add_assoc, h.physical_add hx hd hm hfg n hn,
    h.physical_add hx hd hm hg n hn, iteratedDeriv_add hf'.contDiffAt hg'.contDiffAt, add_assoc]

theorem physical_four_add (h : ReadSlice L J) (hx : x ∈ Ioo 0 L)
    (hd : HasDerivAt (J 3) (J 4 x) x) (hm : 0 < m) (hf : ContDiff ℝ 4 f) :
    let s := m*x
    let v := physical m (J 0)
    deriv (f+v) s = deriv f s + deriv v s ∧
    deriv (deriv (f+v)) s = deriv (deriv f) s + deriv (deriv v) s ∧
    deriv (deriv (deriv (deriv (f+v)))) s =
      deriv (deriv (deriv (deriv f))) s + deriv (deriv (deriv (deriv v))) s := by
  have hh := h.physical_add hx hd hm hf
  simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using
    And.intro (hh 1 (by decide)) (And.intro (hh 2 (by decide)) (hh 4 le_rfl))

theorem physical_four_split (h : ReadSlice L J) (hx : x ∈ Ioo 0 L)
    (hd : HasDerivAt (J 3) (J 4 x) x) (hm : 0 < m)
    (hf : ContDiff ℝ 4 f) (hg : ContDiff ℝ 4 g) :
    let s := m*x
    let v := g + physical m (J 0)
    deriv (f+v) s = deriv f s + deriv v s ∧
    deriv (deriv (f+v)) s = deriv (deriv f) s + deriv (deriv v) s ∧
    deriv (deriv (deriv (deriv (f+v)))) s =
      deriv (deriv (deriv (deriv f))) s + deriv (deriv (deriv (deriv v))) s := by
  have hh := h.physical_split hx hd hm hf hg
  simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using
    And.intro (hh 1 (by decide)) (And.intro (hh 2 (by decide)) (hh 4 le_rfl))

#print axioms add_jet
#print axioms physical_jet
#print axioms physical_add
#print axioms physical_split
#print axioms physical_four_add
#print axioms physical_four_split
end ReadSlice
end LengthGrowth.RotatingFront.Rows.Join
