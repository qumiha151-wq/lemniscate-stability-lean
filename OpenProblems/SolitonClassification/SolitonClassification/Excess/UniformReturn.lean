import SolitonClassification.Excess.TangentRecovery

/-! # Uniform tangent recovery on the interior return -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Excess

section

variable {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ}
variable {C ε : ℝ} {p : Profile} {E : ℂ} {y₀ : ℕ → ℝ}

namespace Winding

/-- Physical time in an end chart. The two copies of the peak are
separated by one period. -/
def clock (p : Profile) (e t : ℝ) := p.arcAt (parameter e t)
def head (p : Profile) := clock p (-1) (-(ρ/2))
def tail (p : Profile) := clock p 1 (-(ρ/2))+p.c.period
def margin := D*ρ/4
theorem margin_pos : 0<margin := by
  have a := D_pos
  have b := ρ_pos
  unfold margin
  positivity

theorem clearance (g : Vanishing P) (k : ∀ᶠ n in atTop, Narrow (P n) C) :
    ∀ᶠ n in atTop, afterWave (P n) C+(P n).A*margin ≤ head (P n) ∧
      tail (P n)+(P n).A*margin ≤ beforeWave (P n) C := by
  have j : halfTime<halfTime+margin := lt_add_of_pos_right _ margin_pos
  have a := (g.critical.duration_limit k (e:=1) (by norm_num)).eventually_lt_const j
  have b := (g.critical.duration_limit k (e:= -1) (by norm_num)).eventually_lt_const j
  filter_upwards [a,b] with n i l
  let p := P n
  change rightTime p C<_ at i
  change leftTime p C<_ at l
  have u := mul_le_mul_of_nonneg_left i.le p.Ap.le
  have w := mul_le_mul_of_nonneg_left l.le p.Ap.le
  change afterWave p C+_≤head p ∧ tail p+_≤beforeWave p C
  simp only [head,tail,clock,afterWave,beforeWave,Profile.arcAt,parameter,margin] at *
  constructor <;> linarith only [u,w]

theorem ordered (g : Vanishing P) :
    ∀ᶠ n in atTop, head (P n) ≤ tail (P n) := by
  have i : 2*halfTime+D*ρ<minLength := by
    have s : ρ<2 := by unfold ρ;norm_num
    unfold minLength
    linarith only [mul_lt_mul_of_pos_left s D_pos]
  filter_upwards [g.critical.leading.eventually_const_lt i] with n h
  rw [Profile.length,lt_div_iff₀ (P n).Ap] at h
  simp only [head,tail,clock,Profile.arcAt,parameter]
  linarith only [h]

end Winding

end

/-! ## Every observation window stays inside the return arc -/

section

variable {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ}
variable {C ε : ℝ} {p : Profile} {E : ℂ} {y₀ : ℕ → ℝ}

namespace Winding

open Local

def span := margin/room
theorem span_pos : 0<span := div_pos margin_pos room_pos

theorem fits (l : 1≤p.A) (x : ℝ) :
    width p x*span ≤ p.A*margin := by
  have b := mul_le_mul_of_nonneg_right (width_le l x) span_pos.le
  refine b.trans_eq ?_
  have v := room_pos
  unfold span
  field_simp

theorem window_loss (g : Vanishing P) (r : ∀ n, y₀ n ∈ Icc (head (P n)) (tail (P n))) :
    Tendsto (fun n => widthLoss (P n) (y₀ n) span (inward (P n))) atTop (𝓝 0) := by
  obtain ⟨C,k⟩ := g.critical.narrow.exists
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ (g.physical_loss k)
  · have u := mul_pos (pos (P n) (y₀ n)) span_pos
    exact waste_nn _ (inward_norm _) ((sub_le_self _ u.le).trans (le_add_of_nonneg_right u.le))
  filter_upwards [clearance g k,g.high.eventually_ge_atTop 1] with n i j
  rw [←period_waste]
  have a := fits j (y₀ n)
  apply waste_mono _ (inward_norm _)
  · linarith only [a,i.1,(r n).1]
  · linarith only [a,i.2,(r n).2]

theorem moving (g : Vanishing P) (k : Short P Y W)
    (r : ∀ n, y₀ n ∈ Icc (head (P n)) (tail (P n))) :
    Tendsto (fun n => (P n).T (y₀ n)) atTop (𝓝 (-W 0)) :=
  (test_of_loss span_pos (fun n => inward_norm (P n)) (k.conv.value 0).neg
    k.conv.gen (window_loss g r)).tangent

end Winding

end

/-! ## Uniform convergence on the return between fixed radial points -/

section

variable {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ}
variable {C ε : ℝ} {p : Profile} {E : ℂ} {y₀ : ℕ → ℝ}

theorem Vanishing.sub (g : Vanishing P) (h : Tendsto φ atTop atTop) : Vanishing (P ∘ φ) :=
  ⟨g.high.comp h,g.absolute.comp h⟩

namespace Winding

theorem return_uniform (g : Vanishing P) (k : Short P Y W) (l : 0<ε) :
    ∀ᶠ n in atTop, ∀ x ∈ Icc (head (P n)) (tail (P n)), dist ((P n).T x) (-W 0)<ε := by
  by_contra! h
  obtain ⟨u,i,a⟩ := frequently_iff_seq_forall.mp h
  choose y r b using a
  have q := moving (y₀:=y) (g.sub i) (k.sub i) r
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp q ε l).exists
  exact (b n).not_gt hn

def aligned (p : Profile) (E : ℂ) (s : ℝ) := -p.T s*conj E

theorem aligned_at (p : Profile) (e t : ℝ) (E : ℂ) :
    aligned p E (clock p e t)=tangent p e E t := rfl

theorem periodic (p : Profile) (E : ℂ) : Function.Periodic (aligned p E) p.c.period := by
  have h : Function.Periodic p.T p.c.period := p.c.lowBendingCurve.tangent_periodic
  intro x
  rw [aligned,h _,aligned]

theorem aligned_gap (p : Profile) (u : ‖E‖=1) (x : ℝ) :
    ‖aligned p E x-1‖=dist (p.T x) (-E) := by
  have h : E*conj E=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,u];simp
  rw [aligned,show -p.T x*conj E-1= -(p.T x- -E)*conj E by rw [←h];ring,
    norm_mul,norm_neg,RCLike.norm_conj,u,mul_one,dist_eq_norm]

theorem return_right (g : Vanishing P) (k : Short P Y W) :
    ∀ᶠ n in atTop, ∀ x ∈ Icc (head (P n)) (tail (P n)), 0<(aligned (P n) (W 0) x).re := by
  filter_upwards [return_uniform g k zero_lt_one] with n i x j
  have h := (Complex.abs_re_le_norm _).trans_lt ((aligned_gap _ k.peak x).trans_lt (i x j))
  rw [Complex.sub_re,Complex.one_re] at h
  linarith only [(abs_lt.mp h).1]
end Winding

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.Winding.clearance
#print axioms ClosedSimilarity.Limits.Excess.Winding.ordered
#print axioms ClosedSimilarity.Limits.Excess.Winding.window_loss
#print axioms ClosedSimilarity.Limits.Excess.Winding.moving
#print axioms ClosedSimilarity.Limits.Excess.Winding.return_uniform
#print axioms ClosedSimilarity.Limits.Excess.Winding.return_right
