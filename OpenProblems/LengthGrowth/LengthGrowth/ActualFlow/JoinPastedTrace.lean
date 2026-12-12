import LengthGrowth.ActualFlow.JoinTrace
import LengthGrowth.ActualFlow.JoinMirror
import LengthGrowth.ActualFlow.JoinSymbol

/-! Continuous three-component traces on the moving interval, viewed
as half-line L² functions by padding with zero. -/

noncomputable section
open MeasureTheory Filter
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 750000

variable {L : ℝ → ℝ}

theorem Window.zero_out (b : Window L) (t : ℝ) (ht : 1 ≤ L t) (f : Fin 3 → H) :
    ∀ᵐ x ∂half, 3 * L t / 4 ≤ x → ∀ i : Fin 3, b.W t f i x = 0 := by
  filter_upwards [b.formula t f] with x hx
  intro h i
  have e (n : ℕ) (hn : 0 < n) : cjet (L t) x n = 0 := by
    rw [cjet,cutoff_out ht (Or.inr h) hn,Complex.ofReal_zero]
  simp only [cjet_zero,cutoff_zero ht h,Complex.ofReal_zero,e 1 (by decide),e 2 (by decide),
    mul_zero,zero_mul,add_zero] at hx
  fin_cases i
  · exact hx.1
  · exact hx.2.1
  · exact hx.2.2

/-- Combine the two localized jets, reversing the sign on the first
derivative in the right coordinate. -/
def Window.paste (b : Window L) (t : ℝ) (f g : Fin 3 → H) (i : Fin 3) : H :=
  b.W t f i + (-1 : ℂ) ^ i.val • mirror (L t) (b.W t g i)

private theorem along {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : ℝ → X →L[ℂ] X) (ha : ∀ x, Continuous (fun z => A z x))
    (hb : ∀ z, ‖A z‖ ≤ 1) (hc : Continuous L) {g : ℝ → X} (hg : Continuous g) :
    Continuous (fun t => A (L t) (g t)) :=
  (continuous_apply A ha hb).comp (hc.prodMk hg)

theorem Window.paste_path (b : Window L) (hc : Continuous L)
    {u v : ℝ → Fin 3 → H} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun t => b.paste t (u t) (v t)) := by
  apply continuous_pi
  intro i
  have hu' : Continuous (fun t => b.W t (u t) i) := (_root_.continuous_apply i).comp (b.path hu)
  have hv' : Continuous (fun t => b.W t (v t) i) := (_root_.continuous_apply i).comp (b.path hv)
  have hr : Continuous (fun t => mirror (L t) (b.W t (v t) i)) :=
    along mirror mirror_continuous mirror_bound hc hv'
  unfold paste
  exact hu'.add (hr.const_smul ((-1 : ℂ) ^ i.val))

theorem Window.paste_bound (b : Window L) (t : ℝ) (f g : Fin 3 → H) :
    ‖b.paste t f g‖ ≤ 4 * bound * (‖f‖ + ‖g‖) := by
  have hn := bound_nonneg
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have co (z : Fin 3 → H) : ‖b.W t z i‖ ≤ 4 * bound * ‖z‖ :=
    (norm_le_pi_norm (b.W t z) i).trans ((b.W t).le_of_opNorm_le (b.norm t) z)
  rw [paste,mul_add]
  refine (norm_add_le _ _).trans (add_le_add (co f) ?_)
  rw [norm_smul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact ((mirror (L t)).le_of_opNorm_le (mirror_bound (L t)) _).trans (by
    rw [one_mul]
    exact co g)

theorem Window.paste_ae (b : Window L) (t : ℝ) (f g : Fin 3 → H) :
    ∀ᵐ x ∂half, ∀ i : Fin 3, b.paste t f g i x =
      b.W t f i x + (-1 : ℂ) ^ i.val * (if x < L t then b.W t g i (L t-x) else 0) := by
  refine ae_all_iff.mpr fun i => ?_
  filter_upwards [Lp.coeFn_add (b.W t f i) ((-1 : ℂ) ^ i.val • mirror (L t) (b.W t g i)),
    Lp.coeFn_smul ((-1 : ℂ) ^ i.val) (mirror (L t) (b.W t g i)),
    mirror_ae (L t) (b.W t g i)] with x ha hs he
  rw [paste,ha,Pi.add_apply,hs,Pi.smul_apply,he,smul_eq_mul]

theorem pasted_trace (hc : Continuous L) (hL : ∀ t, 1 ≤ L t)
    {p : Time D} {r : Time Edge.E} {u v : ℝ → Fin 3 → H}
    (hu : Edge.LowTrace p u) (hv : Edge.LowTrace r v) :
    ∃ U : ℝ → Fin 3 → H, Continuous U ∧
      (∀ t, ‖U t‖ ≤ 4 * bound * (‖u t‖ + ‖v t‖)) ∧
      (∀ᵐ t ∂volume, ∀ᵐ x ∂half, x < L t → ∀ i : Fin 3,
        U t i x = pastedJet (L t) x (fun j => (p t).val j x) (fun j => (r t).val j (L t-x))
          (Fin.castLE (by decide : 3 ≤ 5) i)) ∧
      (∀ t, ∀ᵐ x ∂half, L t ≤ x → ∀ i : Fin 3, U t i x = 0) := by
  obtain ⟨b⟩ := window hc hL
  refine ⟨fun t => b.paste t (u t) (v t), b.paste_path hc hu.1 hv.1,
    fun t => b.paste_bound t (u t) (v t), ?_, ?_⟩
  · filter_upwards [b.jet hu,b.jet hv] with t ht he
    filter_upwards [b.paste_ae t (u t) (v t), ht, mirror_eventually (L t) he] with x ha hs hr
    intro hx i
    rw [ha i,if_pos hx,hs i,hr hx i]
    rfl
  · intro t
    filter_upwards [b.paste_ae t (u t) (v t), b.zero_out t (hL t) (u t)] with x ha hz
    intro hx i
    rw [ha i,if_neg (not_lt.mpr hx),mul_zero,add_zero]
    exact hz (by linarith [hL t]) i

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.pasted_trace
