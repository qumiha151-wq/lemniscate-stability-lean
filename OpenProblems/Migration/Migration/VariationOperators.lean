import Migration.RestartDuhamelNonlinearity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Bilinear

noncomputable section
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
variable {h : ℝ}
set_option maxHeartbeats 1000000

private theorem convolution_row (a b : Spectrum h) (n : ℤ) :
    Summable (fun k => a k * b (n-k)) := by
  apply Summable.of_norm
  exact .of_nonneg_of_le (fun _ => norm_nonneg _) (fun k =>
    (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left
      (lp.norm_apply_le_norm (by norm_num : (1:ENNReal) ≠ 0) b (n-k)) (norm_nonneg _)))
    ((abs_summable a).mul_right ‖b‖)

private def productLinear (h : ℝ) : Spectrum h →ₗ[ℝ] Spectrum h →ₗ[ℝ] Spectrum h := by
  refine LinearMap.mk₂ ℝ (product (h:=h)) ?_ ?_ ?_ ?_
  · intro a b c
    apply Subtype.ext
    funext n
    change productMode (a+b) c n = productMode a c n + productMode b c n
    unfold productMode
    rw [←(convolution_row a c n).tsum_add (convolution_row b c n)]
    exact tsum_congr fun k => add_mul (a k) (b k) (c (n-k))
  · intro r a b
    apply Subtype.ext
    funext n
    change productMode (r • a) b n = r • productMode a b n
    unfold productMode
    rw [←(convolution_row a b n).tsum_const_smul r]
    exact tsum_congr fun k => smul_mul_assoc r (a k) (b (n-k))
  · intro a b c
    apply Subtype.ext
    funext n
    change productMode a (b+c) n = productMode a b n + productMode a c n
    unfold productMode
    rw [←(convolution_row a b n).tsum_add (convolution_row a c n)]
    exact tsum_congr fun k => mul_add (a k) (b (n-k)) (c (n-k))
  · intro r a b
    apply Subtype.ext
    funext n
    change productMode a (r • b) n = r • productMode a b n
    unfold productMode
    rw [←(convolution_row a b n).tsum_const_smul r]
    exact tsum_congr fun k => mul_smul_comm r (a k) (b (n-k))

/-- The Wiener product is bounded bilinear on the full path spectrum. -/
def productCLM (h : ℝ) : Spectrum h →L[ℝ] Spectrum h →L[ℝ] Spectrum h :=
  (productLinear h).mkContinuous₂ 1 (fun a b => by rw [one_mul]; exact product_norm a b)

theorem productCLM_apply (a b : Spectrum h) : productCLM h a b = product a b := rfl

/-- A contractive symbol gives a bounded real-linear map on the same space. -/
def multiplierCLM (h : ℝ) (w : ℤ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) :
    Spectrum h →L[ℝ] Spectrum h := by
  let L : Spectrum h →ₗ[ℝ] Spectrum h :=
    { toFun := multiplier w hw
      map_add' := fun a b => Subtype.ext (funext fun n => smul_add (w n) (a n) (b n))
      map_smul' := fun c a => Subtype.ext (funext fun n => smul_comm (w n) c (a n)) }
  exact L.mkContinuous 1 (fun a => by rw [one_mul]; exact multiplier_bound w hw a)

theorem multiplierCLM_apply (w : ℤ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) (a : Spectrum h) :
    multiplierCLM h w hw a = multiplier w hw a := rfl

set_option backward.isDefEq.respectTransparency false in
theorem product_smooth {f g : Spectrum h → Spectrum h}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun a => product (f a) (g a)) := by
  have hc : IsBoundedBilinearMap ℝ (fun x : Spectrum h × Spectrum h => product x.1 x.2) :=
    ContinuousLinearMap.isBoundedBilinearMap (𝕜:=ℝ) (E:=Spectrum h) (F:=Spectrum h)
      (G:=Spectrum h) (productCLM h)
  exact hc.contDiff.comp₂ hf hg

theorem multiplier_smooth (h : ℝ) (w : ℤ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) :
    ContDiff ℝ ∞ (multiplier (h:=h) w hw) :=
  (multiplierCLM h w hw).contDiff

/-- The actual nonlinear part of the mild angle equation is smooth in the
weighted Fourier path variable. No restriction to a Picard ball is needed. -/
theorem rhs_smooth (h : ℝ) : ContDiff ℝ ∞ (angleRhs (h:=h)) := by
  have v := multiplier_smooth h firstSymbol firstSmall
  have w := multiplier_smooth h secondSymbol secondSmall
  have vv := product_smooth v v
  have stress := (product_smooth w w).add
    ((product_smooth vv vv).const_smul (-1/2 : ℝ))
  have prim := (multiplier_smooth h primitiveSymbol primitiveSmall).comp stress
  exact ((product_smooth vv w).const_smul (-(5/2) : ℝ)).add (product_smooth v prim)

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.rhs_smooth
