import Migration.Carrier.Departure.ClassicalProfile
import Migration.Carrier.Reconstruction.AdmissibleTests

/-! # An ancient free elastic flow on the periodic cell with quadratic error -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Departure

section

open Frequency CellFourier Modulation Modulation.Vertical
variable {V : Jet} {δ d s : ℝ}
  (D : JacobiBasis 0) (j : ℕ) (X : Space) (i : Fin 6) (r x : ℝ)

variable {a : ℝ → ℝ} {t : ℝ}
open Reconstruction.Fourth
variable {W : ℝ → Jet} {y : ℝ}

def cell (W : ℝ → Jet) : ℝ → ℝ → ℂ :=
  (fun _ => wave) + moving (fun _ _ => 1) W

theorem cell_value (W : ℝ → Jet) (t : ℝ) : cell W t = (W t).graph 1 := by
  funext x
  simp [cell,Jet.graph,moving,dressed,mul_comm]

theorem cell_four (W : ℝ → Jet) (t : ℝ) : ContDiff ℝ 4 (cell W t) :=
  (finite wave_smooth 4).add ((contDiff_const.mul
    (contDiff_const.mul (finite T_smooth 4))).mul
      (Complex.ofRealCLM.contDiff.comp (jet_four (W t))))

theorem stationary_fields (t x : ℝ) : fields (fun _ => wave) t x = base := by
  have u : frame wave = (fun _ => 1) := frame_eq
    (funext fun x => by rw [(wave_d x).deriv,Pi.mul_apply,one_mul])
  simp [fields,u,base,frozen,dt]

theorem cell_fields (h : HasDerivAt (fun s => (W s).v x) y t) :
    fields (cell W) t x = base + normalMap x (entries (W t) x y) := by
  have a : DifferentiableAt ℝ (fun _ : ℝ => (1:ℂ)) t := differentiableAt_const _
  have d := moving_d (Z:=fun _ _ => 1) a h
  rw [cell,Reconstruction.Fourth.fields_add (X:=fun _ => wave) (finite wave_smooth 4)
    ((contDiff_const.mul (contDiff_const.mul (finite T_smooth 4))).mul
      (Complex.ofRealCLM.contDiff.comp (jet_four (W t))))
    (differentiableAt_const _) d.differentiableAt,stationary_fields,
    moving_fields (Z:=fun _ _ => 1) contDiff_const a h]
  simp [changes,da,dt,main,Vertical.mix,normalMap]

end

/-! ## A classical solution with no neglected terms and a fixed advance -/

section

open Frequency CellFourier Modulation Modulation.Vertical
variable {V : Jet} {δ d s : ℝ}
  (D : JacobiBasis 0) (j : ℕ) (X : Space) (i : Fin 6) (r x : ℝ)

variable {a : ℝ → ℝ} {t : ℝ}
open Reconstruction.Fourth
variable {W : ℝ → Jet} {y : ℝ}

variable {D : JacobiBasis 0} {j : ℕ} {X : Space} {B : ℝ}
  (b : Exact D j V δ X) (p : V.Negative Jet.ground)

def history (D : JacobiBasis 0) (j : ℕ) (V : Jet) (δ : ℝ) (X : Space) (a : ℝ → ℝ) :=
  cell (fun s => profile D j V δ X (a s))

structure CellLaw (U : ℝ → ℝ → ℂ) (t : ℝ) : Prop where
  four : ContDiff ℝ 4 (U t)
  time : ∀ x, DifferentiableAt ℝ (fun s => U s x) t
  shift : ∀ x, U t (x+2*π) = U t x + step
  safe : ∀ x, ‖frame (U t) x - 1‖ ≤ 1/18
  regular : ∀ x, deriv (U t) x ≠ 0
  equation : ∀ x, normalDefect U t x = 0

include b p in
theorem Exact.solution (d : ∀ s, HasDerivAt a (growth * a s) s)
    (l : 0 < a t) (h : a t < 1) : CellLaw (history D j V δ X a) t := by
  let U := history D j V δ X a
  let r : Amplitude := ⟨a t,l,h.le⟩
  have A (x : ℝ) := profile_time D j X x V δ d (show |a t| < 1 by rwa [abs_of_pos l])
  have F : ContDiff ℝ 4 (U t) := cell_four _ _
  have m (x : ℝ) : fields U t x = base + normalMap x (branch D j V δ X (r,x)) := by
    unfold U history
    rw [cell_fields x (A x)]
    exact congrArg (fun z => base + normalMap x z) (profile_entries D j X x V δ r)
  have z (x : ℝ) : ‖frame (U t) x - 1‖ ≤ 1/18 := by
    change ‖(fields U t x).1 - 1‖ ≤ _
    rw [m]
    exact b.safe (r,x)
  have g (x : ℝ) := Wiener.Polynomial.geometric (x:=x) F one_ne_zero one_ne_zero
    (by simpa only [inv_one,mul_one] using z x)
  refine ⟨F,?_,?_,z,?_,?_⟩
  · intro x
    exact (differentiableAt_const (wave x)).add (moving_d (Z:=fun _ _ => 1)
      (differentiableAt_const _) (A x)).differentiableAt
  · intro x
    rw [history,cell_value]
    exact Jet.graph_shift _ (profile_period D j X _ p δ) _ _
  · intro x
    rw [frame_rep,Pi.mul_apply]
    exact mul_ne_zero (g x).1 (T_ne x)
  · intro x
    apply (g x).2.mp
    rw [m]
    exact Complex.ofReal_eq_zero.mp (congrFun b.equation (r,x))

end

/-! ## Quadratic contact in the full spatial and time jet -/

section

open Frequency CellFourier Modulation Modulation.Vertical
variable {V : Jet} {δ d s : ℝ}
  (D : JacobiBasis 0) (j : ℕ) (X : Space) (i : Fin 6) (r x : ℝ)

variable {a : ℝ → ℝ} {t : ℝ}
open Reconstruction.Fourth
variable {W : ℝ → Jet} {y : ℝ}

variable {D : JacobiBasis 0} {j : ℕ} {X : Space} {B : ℝ}
  (b : Exact D j V δ X) (p : V.Negative Jet.ground)

theorem profile_error (V : Jet) (δ : ℝ) (u : Amplitude)
    (D : JacobiBasis 0) (j : ℕ) (X : Space) :
    |select (entries (profile D j V δ X u) x (profileSpeed D j V δ X u x)) i -
        (u:ℝ)*δ*select (seed V x) i| ≤ (u:ℝ)^2*(cost j*‖X‖) := by
  rw [profile_entries]
  have e : select (branch D j V δ X (u,x)) i - (u:ℝ)*δ*select (seed V x) i =
      higher D j X i u x := by
    rw [higher_eq]
    fin_cases i <;> exact add_sub_cancel_left _ _
  rw [e]
  exact higher_size D j X i x u

def clock (r t : ℝ) := r * exp (growth*t)

theorem clock_d (r t : ℝ) : HasDerivAt (clock r) (growth * clock r t) t := by
  apply ((((hasDerivAt_id' t).const_mul growth).exp).const_mul r).congr_deriv
  unfold clock
  ring

theorem clock_range {r : ℝ} (l : r ∈ Ioo (0:ℝ) 1) (z : t ≤ 0) :
    clock r t ∈ Ioo (0:ℝ) 1 :=
  ⟨mul_pos l.1 (exp_pos _), lt_of_le_of_lt
    (mul_le_of_le_one_right l.1.le (exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos growth_pos.le z))) l.2⟩

include b p in
theorem Exact.ancient {r : ℝ} (l : r ∈ Ioo (0:ℝ) 1) (z : t ≤ 0) :
    CellLaw (history D j V δ X (clock r)) t :=
  b.solution p (clock_d r) (clock_range l z).1 (clock_range l z).2

theorem ancient_branch (j : ℕ) :
    ∃ (D : JacobiBasis 0) (V : Jet) (B : ℝ), V.Negative Jet.ground ∧
      mass V.v = 1 ∧ V.jump < 0 ∧ 0 ≤ B ∧
      ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ X, Exact D j V δ X ∧
        ∀ r ∈ Ioo (0:ℝ) 1, ∀ t ≤ (0:ℝ),
          CellLaw (history D j V δ X (clock r)) t ∧
          ∀ x i, |select (entries (profile D j V δ X (clock r t)) x
            (profileSpeed D j V δ X (clock r t) x)) i - clock r t*δ*select (seed V x) i| ≤
            cost j*B*(clock r t*δ)^2 := by
  obtain ⟨D,V,B,n,m,w,k,h⟩ := oriented_branch j
  refine ⟨D,V,B,n,m,w,k,?_⟩
  filter_upwards [h] with δ z
  obtain ⟨X,u,l⟩ := z
  refine ⟨X,u,fun r p t m => ⟨u.ancient n p m, fun x i => ?_⟩⟩
  have a := clock_range p m
  apply (profile_error i x V δ ⟨_,a.1,a.2.le⟩ D j X).trans
  change (clock r t)^2*(cost j*‖X‖) ≤ _
  rw [show cost j*B*(clock r t*δ)^2 = (clock r t)^2*(cost j*(B*δ^2)) by ring]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left l (cost_pos j).le) (sq_nonneg _)

end

end Departure

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Departure.cell_four
#print axioms MigrationGeometry.Carrier.Departure.cell_fields
#print axioms MigrationGeometry.Carrier.Departure.Exact.solution
#print axioms MigrationGeometry.Carrier.Departure.ancient_branch
