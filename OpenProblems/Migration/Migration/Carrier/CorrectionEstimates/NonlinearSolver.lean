import Migration.Carrier.CorrectionEstimates.FiveLoads

/-! # A real solution of the split nonlinear correction system -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace CorrectionEstimates

section
open TimeFourier TimeAlgebra SpectralData FieldAlgebra
open TimeSynthesis (LogBound upper lower)
open SlowHeat.Parameters RegularCorrection
variable {N κ A B C D K L t q a b c d u v r s : ℝ} {k J j ℓ : ℕ}
variable {X Y : ℝ → ℝ} {x y : Solution} {F G H : Field} {m : SlowHeat.Band}
variable {P Q T : Family} {W U : Coefficient}
open MigrationGeometry.Density (Parity)
variable {σ τ : ℂ} {p : Background}

def Signed (σ : ℂ) (F : Field) := ∀ t, Parity σ (fun q => ↑(F t q))

namespace Signed

theorem per (h : Signed σ F) (t q : ℝ) : F t (q+2*π) = F t q :=
  Complex.ofReal_injective ((h t).per q)

theorem flip (h : Signed σ F) (t q : ℝ) : (F t (π-q):ℂ) = σ * ↑(F t q) :=
  (h t).flip q

theorem add (h : Signed σ F) (j : Signed σ G) : Signed σ (F+G) := by
  intro t
  constructor
  · intro q; simp only [Pi.add_apply,h.per,j.per]
  intro q; simp only [Pi.add_apply,Complex.ofReal_add,h.flip,j.flip,mul_add]

theorem sub (h : Signed σ F) (j : Signed σ G) : Signed σ (F-G) := by
  intro t
  constructor
  · intro q; simp only [Pi.sub_apply,h.per,j.per]
  intro q; simp only [Pi.sub_apply,Complex.ofReal_sub,h.flip,j.flip,mul_sub]

theorem smul (h : Signed σ F) (a : ℝ) : Signed σ (a • F) := by
  intro t
  constructor
  · intro q; simp only [Pi.smul_apply,h.per]
  intro q
  simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,h.flip]
  ring

theorem mul (h : Signed σ F) (j : Signed τ G) : Signed (σ*τ) (F*G) := by
  intro t
  constructor
  · intro q; simp only [Pi.mul_apply,h.per,j.per]
  intro q; simp only [Pi.mul_apply,Complex.ofReal_mul,h.flip,j.flip]; ring

theorem even_mul (h : Signed 1 F) (j : Signed σ G) : Signed σ (F*G) := by
  simpa only [one_mul] using h.mul j

theorem mul_even (h : Signed σ F) (j : Signed 1 G) : Signed σ (F*G) := by
  simpa only [mul_one] using h.mul j

theorem odd_mul (h : Signed (-1) F) (j : Signed (-1) G) : Signed 1 (F*G) := by
  simpa using h.mul j

theorem one : Signed 1 1 := by
  intro t
  exact ⟨fun _ => rfl,fun _ => (one_mul _).symm⟩

theorem constant (f : ℝ → ℝ) : Signed 1 (fun t _ => f t) :=
  fun _ => ⟨fun _ => rfl,fun _ => (one_mul _).symm⟩

theorem map (h : Signed 1 F) (f : ℝ → ℝ) : Signed 1 (fun t q => f (F t q)) := by
  intro t
  constructor
  · intro q; simp only [h.per]
  intro q
  have e : F t (π-q) = F t q := Complex.ofReal_injective (by rw [h.flip,one_mul])
  simp only [e,one_mul]

theorem inv (h : Signed 1 F) : Signed 1 F⁻¹ := h.map (·⁻¹)
theorem root (h : Signed 1 F) : Signed 1 (FieldAlgebra.root F) := h.map (fun a => √(1+2*a)-1)
theorem recip (h : Signed 1 F) : Signed 1 (FieldAlgebra.recip F) := h.map (fun a => (1+a)⁻¹-1)
theorem square (h : Signed 1 F) : Signed 1 (F^2) := h.map (·^2)

theorem div (h : Signed σ F) (j : Signed 1 G) : Signed σ (F/G) := by
  rw [div_eq_mul_inv]; exact h.mul_even j.inv

theorem sine : Signed 1 FieldAlgebra.sine :=
  fun _ => ⟨fun q => by simp [FieldAlgebra.sine], fun q => by simp [FieldAlgebra.sine]⟩

theorem cosine : Signed (-1) FieldAlgebra.cosine :=
  fun _ => ⟨fun q => by simp [FieldAlgebra.cosine], fun q => by simp [FieldAlgebra.cosine]⟩

theorem read [v : Valid k N] (i : SpectralData.Part) (x : Solution) :
    Signed i.sign (field k N i x) := field_parity i x

end Signed

end

/-! ## Symmetries of the background, the moving weights and the fixed inputs -/

section
open TimeFourier TimeAlgebra SpectralData FieldAlgebra
open TimeSynthesis (LogBound upper lower)
open SlowHeat.Parameters RegularCorrection
variable {N κ A B C D K L t q a b c d u v r s : ℝ} {k J j ℓ : ℕ}
variable {X Y : ℝ → ℝ} {x y : Solution} {F G H : Field} {m : SlowHeat.Band}
variable {P Q T : Family} {W U : Coefficient}
open MigrationGeometry.Density (Parity)
variable {σ τ : ℂ} {p : Background}

structure Reflected (p : Background) (N : ℝ) (m : SlowHeat.Band) : Prop where
  eps : Signed 1 (p.eps N m)
  cut : Signed 1 (p.cut N m)
  y : Signed 1 (p.y N m)
  z : Signed (-1) (p.z N m)
  zq : Signed 1 (p.zq N m)
  b : Signed 1 (p.b N m)
  w : Signed 1 (p.w N m)
  L : Signed (-1) (p.L N m)
  Lq : Signed 1 (p.Lq N m)
  Z : Signed (-1) (p.Z N m)
  bw : Signed 1 (p.bw N m)
  zw : Signed (-1) (p.zw N m)
  iw : Signed (-1) (p.iw N m)
  ew : Signed 1 (p.ew N m)
  pw : Signed 1 (p.pw N m)
  endw : Signed (-1) (p.endw N m)

theorem depth_sign (J : ℕ) (κ N : ℝ) (m : SlowHeat.Band) : Signed 1 (depth J κ N m) :=
  Signed.constant _

theorem width_sign (J : ℕ) (κ N : ℝ) (m : SlowHeat.Band) : Signed 1 (width J κ N m) :=
  (Signed.sine.map abs).add (depth_sign J κ N m)

theorem mass_sign (J : ℕ) (κ N : ℝ) (m : SlowHeat.Band) : Signed 1 (massWeight J κ N m) := by
  have i : Signed 1 (cosine ^ 2) := by rw [sq]; exact Signed.cosine.odd_mul Signed.cosine
  exact Signed.sine.square.add ((depth_sign J κ N m).square.even_mul i)

theorem relative_sign (J : ℕ) (κ N : ℝ) (m : SlowHeat.Band) : Signed (-1) (relativeCos J κ N m) :=
  ((depth_sign J κ N m).div (width_sign J κ N m)).even_mul Signed.cosine

namespace Reflected
variable (h : Reflected p N m)
include h

theorem mask : Signed 1 (p.mask N m) := Signed.sine.even_mul h.cut
theorem localSlope : Signed (-1) (p.localSlope N m) := h.mask.even_mul h.L
theorem localBend : Signed 1 (p.localBend N m) := h.mask.even_mul h.Lq

theorem localized (J : ℕ) (κ : ℝ) : Signed 1 (p.localInv J κ N m) :=
  h.cut.even_mul (Signed.sine.div (width_sign J κ N m))

theorem shift (J : ℕ) (κ : ℝ) : Signed (-1) (p.slopeShift J κ N m) :=
  ((h.localized J κ).even_mul h.z).add
    ((width_sign J κ N m).inv.even_mul (h.L.sub ((depth_sign J κ N m).even_mul Signed.cosine)))

theorem startHeight : Signed 1 (p.startHeight N m) :=
  ((((Signed.cosine.mul_even h.cut).odd_mul (h.localSlope.mul_even h.bw)).sub
    (h.localBend.even_mul h.bw)).smul 2).sub h.ew

theorem centerMass : Signed 1 (p.centerMass N m) :=
  let u := (Signed.one.add h.b.root).even_mul (h.localSlope.odd_mul h.zw)
  let v := (Signed.one.add (h.b.root.smul (1/2)).recip).even_mul
    (h.localSlope.odd_mul (h.localSlope.mul_even h.bw))
  ((u.smul 2).add v).sub h.pw

theorem startMass (J : ℕ) (κ : ℝ) : Signed 1 (p.startMass J κ N m) :=
  let w := (width_sign J κ N m).inv
  ((h.localized J κ).even_mul h.centerMass).add
    (((h.Z.odd_mul (w.even_mul h.endw)).smul 2).add
      ((w.even_mul (h.L.sub h.Z)).odd_mul h.endw))

end Reflected

end

/-! ## Symmetry of the relative unknowns and of the mass change -/

section
open TimeFourier TimeAlgebra SpectralData FieldAlgebra
open TimeSynthesis (LogBound upper lower)
open SlowHeat.Parameters RegularCorrection
variable {N κ A B C D K L t q a b c d u v r s : ℝ} {k J j ℓ : ℕ}
variable {X Y : ℝ → ℝ} {x y : Solution} {F G H : Field} {m : SlowHeat.Band}
variable {P Q T : Family} {W U : Coefficient}
open MigrationGeometry.Density (Parity)
variable {σ τ : ℂ} {p : Background}

namespace Reflected
variable (h : Reflected p N m) (k J : ℕ) (κ : ℝ) (x : Solution) [v₀ : Valid k N]
include h

theorem strain : Signed 1 (p.strain k J κ N m x) :=
  h.b.add (h.eps.even_mul ((width_sign J κ N m).inv.even_mul
    (Signed.read (k:=k) (N:=N) .density x)))

theorem disp : Signed (-1) (p.displacement k J κ N m x) :=
  (h.shift J κ).add (h.eps.even_mul ((width_sign J κ N m).inv.even_mul
    (Signed.read (k:=k) (N:=N) .slope x)))

theorem square : Signed 1 (p.squareShift k J κ N m x) :=
  let u := h.disp k J κ x
  (u.odd_mul u).add (((relative_sign J κ N m).odd_mul u).smul 2)

theorem average : Signed 1 (p.average k J κ N m x) :=
  (((h.strain k J κ x).root).add h.b.root).smul (1/2)

theorem contrast : Signed 1 (p.contrast k J κ N m x) :=
  let u := (h.strain k J κ x).root
  let w := ((width_sign J κ N m).square.div (mass_sign J κ N m)).even_mul (h.square k J κ x)
  ((u.add w).add (u.even_mul w)).recip

theorem densityFactor : Signed 1 (p.densityFactor k J κ N m x) :=
  let u := h.square k J κ x
  let z := (h.average k J κ x).recip
  let w := (mass_sign J κ N m).div (width_sign J κ N m).square
  (u.add (w.even_mul z)).add (u.even_mul z)

theorem slopeFactor : Signed (-1) (p.slopeFactor k J κ N m x) :=
  let u := (h.disp k J κ x).add (h.shift J κ)
  let z := h.b.root
  (u.add (((relative_sign J κ N m).mul_even z).smul 2)).add (z.even_mul u)

theorem mass : Signed 1 (p.pLoad k J κ N m x) :=
  let z := (h.densityFactor k J κ x).even_mul (Signed.read (k:=k) (N:=N) .density x)
  let u := (h.slopeFactor k J κ x).odd_mul (Signed.read (k:=k) (N:=N) .slope x)
  (h.startMass J κ).add (z.add u)

end Reflected

end

/-! ## Reflection signs for both splits and all five ports -/

section
open TimeFourier TimeAlgebra SpectralData FieldAlgebra
open TimeSynthesis (LogBound upper lower)
open SlowHeat.Parameters RegularCorrection
variable {N κ A B C D K L t q a b c d u v r s : ℝ} {k J j ℓ : ℕ}
variable {X Y : ℝ → ℝ} {x y : Solution} {F G H : Field} {m : SlowHeat.Band}
variable {P Q T : Family} {W U : Coefficient}
open MigrationGeometry.Density (Parity)
variable {σ τ : ℂ} {p : Background}

namespace Reflected
variable (h : Reflected p N m) (k J : ℕ) (κ : ℝ) (x : Solution) [v₀ : Valid k N]
include h

theorem height_low : Signed 1 (p.gLow k J κ N m x) := by
  have r := fun i => Signed.read (N:=N) (k:=k) i x
  have a := Signed.cosine.odd_mul ((h.disp k J κ x).mul_even (r (.quotient false)))
  have b := (h.Lq.add ((depth_sign J κ N m).even_mul Signed.sine)).even_mul (r .density)
  have c := (h.strain k J κ x).even_mul (r (.second false))
  exact ((a.sub b).sub c).smul 2

theorem height_high : Signed 1 (p.gHigh k J κ N m x) := by
  have r := fun i => Signed.read (N:=N) (k:=k) i x
  have a := Signed.cosine.odd_mul ((h.disp k J κ x).mul_even (r (.quotient true)))
  have b := h.zq.even_mul ((h.localized J κ).even_mul (r .density))
  have c := ((h.y.add h.w).sub ((depth_sign J κ N m).even_mul Signed.sine)).even_mul (r .turn)
  have d := ((Signed.cosine.mul_even h.cut).mul_even h.b).odd_mul (r .slope)
  have e := (h.strain k J κ x).even_mul (r (.second true))
  have f := h.eps.even_mul ((r .height).even_mul (r .turn))
  exact h.startHeight.add ((((((a.sub b).sub c).add d).sub e).sub f).smul 2)

theorem flux_loss : Signed (-1) (p.fluxLoss k J κ N m x) := by
  have r := fun i => Signed.read (N:=N) (k:=k) i x
  have t := h.localized J κ
  have z := h.cut.even_mul h.z
  have f := (h.localSlope.odd_mul h.iw).add (h.eps.even_mul ((r .slope).odd_mul h.iw))
  have b := h.eps.even_mul ((t.even_mul (r .density)).even_mul h.iw)
  have s := (h.cut.even_mul h.cut).even_mul
    ((((h.z.add h.z).add h.localSlope).mul_even f).add ((h.eps.even_mul (r .slope)).mul_even f))
  have u := (Signed.one.add (h.average k J κ x).recip).even_mul b
  have y := (Signed.one.add (h.strain k J κ x).root).even_mul
    ((Signed.one.add (z.odd_mul z).recip).even_mul s)
  exact t.even_mul ((Signed.one.add (h.contrast k J κ x)).even_mul
    ((Signed.one.add h.b.root.recip).even_mul (u.add y)))

theorem data (i : Port) : Signed i.sign (p.data k J κ N m x i) := by
  have r := fun i => Signed.read (N:=N) (k:=k) i x
  cases i with
  | g₀ => exact h.height_low k J κ x
  | g₁ => exact h.height_high k J κ x
  | j₀ => exact (h.contrast k J κ x).even_mul (r (.current false))
  | j₁ => exact ((h.contrast k J κ x).even_mul (r (.current true))).sub (h.flux_loss k J κ x)
  | p => exact h.mass k J κ x

end Reflected

end

/-! ## Reconstruct the real right-hand sides from the five port fields -/

section
open TimeFourier TimeAlgebra SpectralData FieldAlgebra
open TimeSynthesis (LogBound upper lower)
open SlowHeat.Parameters RegularCorrection
variable {N κ A B C D K L t q a b c d u v r s : ℝ} {k J j ℓ : ℕ}
variable {X Y : ℝ → ℝ} {x y : Solution} {F G H : Field} {m : SlowHeat.Band}
variable {P Q T : Family} {W U : Coefficient}
open MigrationGeometry.Density (Parity)
variable {σ τ : ℂ} {p : Background}

namespace Background
variable (p : Background) (k J : ℕ) (κ : ℝ) (N : ℝ) (m : SlowHeat.Band) (x : Solution)

def rightG : Field := (width J κ N m)⁻¹ * p.gLow k J κ N m x + p.gHigh k J κ N m x
def rightJ : Field := p.jLow k J κ N m x + width J κ N m * p.jHigh k J κ N m x
def rightP : Field := width J κ N m * p.pLoad k J κ N m x + SlowSource.squareData m J N κ

end Background

open MovingSolver
open MovingDensity (State)

def realCast (F : Field) (t q : ℝ) := (F t q : ℂ)

structure Solved (k J : ℕ) (κ N : ℝ) (m : SlowHeat.Band) (p : Background)
    (x : Solution) (s : ℝ → State) : Prop where
  small : ‖x‖≤radius N κ
  safe : Safe k J κ N m p x
  real : RealOutput x s
  records : Records k N (thickness m J N κ) x s
  equation : TimeSynthesis.Equation (thickness m J N κ) s
    (realCast (p.rightG k J κ N m x)) (realCast (p.rightJ k J κ N m x))
    (realCast (p.rightP k J κ N m x))

theorem proj_cast (a : ℝ) : proj ↑a=↑a := rfl

theorem reconstruct {u : Source} (h : Encodes k N (p.data k J κ N m x) u) :
    let r := fun i => realField (force (envelope k N) (thickness m J N κ) u i)
    r .G = realCast (p.rightG k J κ N m x) ∧
    r .J = realCast (p.rightJ k J κ N m x) ∧
    (fun t q => r .P t q + ↑(SlowSource.squareData m J N κ t q)) =
      realCast (p.rightP k J κ N m x) := by
  dsimp only
  refine ⟨?_,?_,?_⟩ <;> funext t q <;>
    simp only [realField,force,assemble,h.at_time,←Complex.ofReal_inv,←Complex.ofReal_mul,
      ←Complex.ofReal_add,proj_cast,Background.data,Background.loads,
      Background.rightG,Background.rightJ,Background.rightP,width,rad,Pi.add_apply,
      Pi.mul_apply,Pi.inv_apply,realCast]

end

/-! ## A single real solution to the three nonlinear split equations -/

section
open TimeFourier TimeAlgebra SpectralData FieldAlgebra
open TimeSynthesis (LogBound upper lower)
open SlowHeat.Parameters RegularCorrection
variable {N κ A B C D K L t q a b c d u v r s : ℝ} {k J j ℓ : ℕ}
variable {X Y : ℝ → ℝ} {x y : Solution} {F G H : Field} {m : SlowHeat.Band}
variable {P Q T : Family} {W U : Coefficient}
open MigrationGeometry.Density (Parity)
variable {σ τ : ℂ} {p : Background}

theorem solve_inputs [v₀ : Valid k N] (b : LoadBounds k J κ N A m p)
    (f : Reflected p N m)
    (r : ∀ x : Solution, ‖x‖≤radius N κ → Safe k J κ N m p x)
    (h : CanCorrect k N κ (thickness m J N κ) (SlowSource.squareData m J N κ) A) :
    ∃ x s, Solved k J κ N m p x s := by
  have n := (radius_pos (zero_lt_two.trans_le v₀.n) κ).le
  have g : Fits k N (A*initial N κ) (p.data k J κ N m 0) :=
    fun i => ⟨(b i).bound 0 (by simpa using n),f.data k J κ 0 i⟩
  have w : ∀ x y : Solution, ‖x‖≤radius N κ → ‖y‖≤radius N κ →
      Fits k N (A*variation N κ*‖x-y‖) (p.data k J κ N m x-p.data k J κ N m y) :=
    fun x y i j l => ⟨(b l).change x y i j,(f.data k J κ x l).sub (f.data k J κ y l)⟩
  obtain ⟨x,i,u,⟨s,t,d,e⟩,a⟩ := corrected_fields n h g w
  obtain ⟨v,z,l⟩ := reconstruct a
  dsimp only at v z l e
  rw [v,z,l] at e
  exact ⟨x,s,i,r x i,t,d,e⟩

/-- The fixed point is obtained for the explicit five-component map. Only bounds
and symmetries of background profiles are assumed, with no inverse or estimate for
the nonlinear forcing in the hypotheses. -/
theorem solution [hk : Fact (2≤k)] (h : Regime k J κ) (w : ProfileBounds k J κ p)
    (e : p.EndEstimate k J κ) :
    ∀ᶠ N in atTop, (∃ m : SlowHeat.Band, m.m=count N) ∧
      ∀ m : SlowHeat.Band, m.m=count N → Reflected p N m →
        ∃ x s, Solved k J κ N m p x s := by
  obtain ⟨X,u,b⟩ := w.bounded h e
  filter_upwards [correction_at_scale hk.out h.order h.pos h.range u,b,w.safe h,
    eventually_ge_atTop 2] with N a t v n
  let _ : Valid k N := ⟨n,hk.out⟩
  exact ⟨a.1,fun m i f => solve_inputs (t m i) f (v m i) (a.2 m i)⟩

end

end CorrectionEstimates

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Signed.mul
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Signed.map
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Signed.read
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.mass_sign
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Reflected.shift
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Reflected.startHeight
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Reflected.startMass
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Reflected.disp
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Reflected.contrast
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Reflected.mass
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Reflected.height_low
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Reflected.height_high
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Reflected.flux_loss
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Reflected.data
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.reconstruct
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.solve_inputs
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.solution
