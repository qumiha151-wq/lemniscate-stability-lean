import Migration.Carrier.CellFourier.PhysicalEvaluation

/-! # The horizontal physical variation recovered from complex Fourier coefficients -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace CellFourier

section

open Frequency Evolution LongPeriod
variable {a b : ℝ} {N : ℤ} {j k : ℕ} {p q : ℤ → Paths a b}
  {f g : ℝ → ℝ → ℂ} (τ : Icc a b) (x : ℝ)

open PhaseLinear Macro TwoModes
variable {A B σ : ℝ} (d : Dilation A B a b σ) {y z : Slot → Paths a b}

theorem smooth_sum {f : ℝ → ℂ} (s : SmoothCell f) (x : ℝ) :
    HasSum (fun l => cf 0 f l * Frequency.mode 0 l x) (f x) :=
  recover s.cyc s.smooth.continuous (smooth_fast s.cyc s.smooth).summable_norm x

theorem normal_row_value (N : ℤ) (y : Slot → Paths a b) (m : ℤ) :
    HasSum (fun l => term (normalLift y) τ ((N:ℝ)⁻¹*x) x (m,l))
      (Center.normalX x * (component y false m τ * tone (waveNo N m) x) +
       Center.normalY x * (component y true m τ * tone (waveNo N m) x)) := by
  apply (((smooth_sum normalX_cell x).mul_right _).add
    ((smooth_sum normalY_cell x).mul_right _)).congr_fun
  intro l
  simp only [term,normalLift,ContinuousMap.add_apply,ContinuousMap.smul_apply,
    smul_eq_mul,component,TwoModes.X,TwoModes.Y,tone_scaled N]
  ring

theorem normal_value (n : 0 < N) (s : OrderSum (bandSize N) j y) :
    value N (normalOut N y) τ x = PhaseLinear.along x (plane N y τ x) := by
  have r : Mixed wt 0 wt 0 (normalLift y) := by
    apply (mixed_iff wt_pos wt_pos).mpr
    simpa only [pow_zero,one_mul] using (normal_bound s).1.absolute (weight_one N) wt_one
  have b i := value_sum τ x (component_bound s i).1
  have u := ((b false).mul_left (Center.normalX x)).add ((b true).mul_left (Center.normalY x))
  have w := (term_sum τ x r ((N:ℝ)⁻¹*x)).hasSum
  have h := w.prod_fiberwise (g:=fun m =>
    Center.normalX x * (component y false m τ * tone (waveNo N m) x) +
    Center.normalY x * (component y true m τ * tone (waveNo N m) x))
    (normal_row_value τ x N y)
  exact (recover_fold τ x n r w).tsum_eq.trans (h.unique u)

end

/-! ## The Fourier horizontal readout is the physical matrix symbol -/

section

open Frequency Evolution LongPeriod
variable {a b : ℝ} {N : ℤ} {j k : ℕ} {p q : ℤ → Paths a b}
  {f g : ℝ → ℝ → ℂ} (τ : Icc a b) (x : ℝ)

open PhaseLinear Macro TwoModes
variable {A B σ : ℝ} (d : Dilation A B a b σ) {y z : Slot → Paths a b}

open Assembly MovingFrame
variable {H : Tangent} {η C : ℝ}
  (g₀ : Dilation A B a b (TwoModes.rate N))

def readSymbol (H : Tangent) (t a x : ℝ) (w h k : Vec) :=
  PhaseLinear.along x (act H.divide.mat t a
    (w - (act H.system.A t a k + act H.system.B t a h)))

theorem horizontal_value (n : 0 < N) (H : Tangent)
    (s : Planar N (supScale a b) j η y z C) :
    value N (horizontal g₀ (supTimes a b) H y z) τ x =
      readSymbol H (TwoModes.rate N * τ) ((N:ℝ)⁻¹ * x) x
        (plane N z τ x) (plane N (lowJet N y) τ x) (plane N (topJet N y) τ x) := by
  obtain ⟨_,u,q⟩ := spatial_rows (supTimes a b) g₀ n H s
  have d := (product_sum g₀ (supTimes a b) n H.divide.mat q).2
  change value N (normalOut N (mult g₀ (supTimes a b) H.divide.mat
    (corrected (supTimes a b) g₀ H y z))) τ x = _
  rw [normal_value τ x n d,plane_mult τ x g₀ n _ q,corrected,u]
  have l : OrderSum (bandSize N) j (topJet N y) :=
    order_scalar (Modulation.clockFactor:ℂ) (s.space 0 (by decide)).1
  have m : OrderSum (bandSize N) j (lowJet N y) :=
    order_scalar (Modulation.clockFactor:ℂ) s.slope.1
  have a₁ := (product_sum g₀ (supTimes a b) n H.system.A l).2
  have a₂ := (product_sum g₀ (supTimes a b) n H.system.B m).2
  have v := (s.time 0 (by decide)).1
  rw [jets_zero] at v
  have h : (supScale a b).out ∘ y = y := rfl
  rw [h,plane_sub τ x v (Assembly.add_mem (fun i => (band_pos N i).le) a₁ a₂),
    plane_add τ x a₁ a₂,plane_mult τ x g₀ n _ l,plane_mult τ x g₀ n _ m]
  rfl

end

/-! ## Taking physical real components commutes with the moving frame -/

section

open PhaseLinear MovingFrame
variable {A B t a x : ℝ} {Y : ℝ → ℝ → ℂ} {H : Tangent}

def cart (v : Vec) := ((v false).re : ℂ) + ((v true).re : ℂ) * Complex.I

theorem cart_pair (v : Vec) (i : Bool) :
    pair (cart v) i = ((v i).re : ℂ) := by
  cases i <;> simp [cart,pair]

theorem cart_add (v w : Vec) : cart (v+w) = cart v + cart w := by
  simp only [cart,Pi.add_apply,Complex.add_re,Complex.ofReal_add]
  ring

theorem cart_sub (v w : Vec) : cart (v-w) = cart v - cart w := by
  simp only [cart,Pi.sub_apply,Complex.sub_re,Complex.ofReal_sub]
  ring

theorem cart_smul (r : ℝ) (v : Vec) : cart ((r:ℂ) • v) = (r:ℂ) * cart v := by
  simp [cart]
  ring

theorem real_entry (P : Plane) (t x : ℝ) (i k : Bool) :
    ((P.mat i k).atTime t x).im = 0 := by
  rw [Plane.mat,component_apply]
  cases i <;> simp [pair]

theorem real_action (P : Plane) (t x : ℝ) (v : Vec) :
    pair (cart (act P.mat t x v)) = act P.mat t x (pair (cart v)) := by
  funext i
  simp only [cart_pair,act,Complex.add_re,Complex.mul_re,real_entry,zero_mul,sub_zero]
  apply Complex.ext <;> simp [real_entry]

theorem along_real (v : Vec) (x : ℝ) :
    (PhaseLinear.along x v).re = (PhaseLinear.along x (pair (cart v))).re := by
  simp [PhaseLinear.along,normal,Center.normalX,Center.normalY,cart_pair]

theorem read_real (h : H.Fits Y A B) (p : t ∈ Icc A B) (a x : ℝ) (w q k : Vec) :
    (readSymbol H t a x w q k).re =
    Modulation.transverse x
      (Modulation.linearPhase (Modulation.da Y t a) (Modulation.da (Modulation.da Y) t a)
        (cart q) (cart k) (cart w) / Modulation.da Y t a) := by
  have l := h.symbol p a x (cart w) 0 (cart q) (cart k)
  rw [readSymbol,along_real,real_action,cart_sub,cart_add,pair_sub,pair_add]
  rw [normalSymbol,PhaseLinear.residual,MovingFrame.System.action] at l
  change PhaseLinear.along x (act H.divide.mat t a
      (pair (cart w) - (act H.principal.mat t a (pair (cart k)) +
        act H.first.mat t a (pair (cart q)) + act Tangent.null.mat t a (pair 0)))) = _ at l
  rw [Tangent.null.apply,show Tangent.null.fn (t,a) 0 = 0 by rfl,pair_zero,add_zero] at l
  rw [show H.system.A = H.principal.mat by rfl,show H.system.B = H.first.mat by rfl]
  rw [real_action H.principal,real_action H.first,l,Complex.ofReal_re]

end

/-! ## The horizontal principal term recovered from arbitrary continuous coefficients -/

section

open Frequency Evolution LongPeriod
variable {a b : ℝ} {N : ℤ} {j k : ℕ} {p q : ℤ → Paths a b}
  {f g : ℝ → ℝ → ℂ} (τ : Icc a b) (x : ℝ)

open PhaseLinear Macro TwoModes
variable {A B σ : ℝ} (d : Dilation A B a b σ) {y z : Slot → Paths a b}

open Assembly MovingFrame
variable {H : Tangent} {η C : ℝ}
  (g₀ : Dilation A B a b (TwoModes.rate N))

def planeJet (N : ℤ) (r : ℕ) (y : Slot → Paths a b) (τ : Icc a b) (x : ℝ) :=
  cart (plane N (jets N r y) τ x)

def point (N : ℤ) (τ x : ℝ) : Modulation.CellPoint :=
  ((N:ℝ)⁻¹,x,TwoModes.rate N * τ,(N:ℝ)⁻¹*x)

theorem horizontal_real {Y : ℝ → ℝ → ℂ} (n : 0 < N) (h : H.Fits Y A B)
    (s : Planar N (supScale a b) j η y z C) :
    (value N (horizontal g₀ (supTimes a b) H y z) τ x).re =
      Modulation.Horizontal.principal Y (point N τ x) (planeJet N 1 y τ x)
        (planeJet N 2 y τ x) (planeJet N 0 z τ x) := by
  rw [horizontal_value τ x g₀ n H s,read_real h (g₀.clock.range _ τ.property),
    lowJet,topJet,plane_smul,plane_smul,plane_smul,cart_smul,cart_smul,
    ← Complex.ofReal_intCast,← Complex.ofReal_inv,cart_smul]
  simp only [Modulation.linearPhase,differential_scale,planeJet,jets_zero]
  rfl

end

end CellFourier

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.CellFourier.normal_value
#print axioms MigrationGeometry.Carrier.CellFourier.horizontal_value
#print axioms MigrationGeometry.Carrier.CellFourier.real_action
#print axioms MigrationGeometry.Carrier.CellFourier.read_real
#print axioms MigrationGeometry.Carrier.CellFourier.horizontal_real
