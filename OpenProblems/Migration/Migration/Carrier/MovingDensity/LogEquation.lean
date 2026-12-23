import Migration.Carrier.MovingDensity.DomainEquivalence

/-! # All logarithmic derivatives of the inverse from two polynomial perturbations -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MovingDensity

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}
variable {w : ℂ} {s : State} {f : Data}
variable {c : Chart}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {n : ℕ} {y : ℝ → E} {t : ℝ}

theorem smul_jet {c : ℝ → ℝ}
    (a : ContDiffAt ℝ ∞ c t) (b : ContDiffAt ℝ ∞ y t) (n : ℕ) :
    iteratedDeriv n (fun x => c x • y x) t =
      ∑ i ∈ Finset.range (n+1), n.choose i •
        (iteratedDeriv i c t • iteratedDeriv (n-i) y t) := by
  simpa only [iteratedDerivWithin_univ] using!
    iteratedDerivWithin_smul (n:=n) (mem_univ t) uniqueDiffOn_univ
      ((a.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt) ((b.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt)

theorem map_jet (l : E →L[ℂ] F) (b : ContDiffAt ℝ ∞ y t) (n : ℕ) :
    iteratedDeriv n (fun x => l (y x)) t = l (iteratedDeriv n y t) := by
  change iteratedDeriv n ((l.restrictScalars ℝ) ∘ y) t = _
  rw [iteratedDeriv_eq_iteratedFDeriv,iteratedDeriv_eq_iteratedFDeriv,
    (l.restrictScalars ℝ).iteratedFDeriv_comp_left b (WithTop.coe_le_coe.mpr le_top)]
  rfl

theorem map_smooth (l : E →L[ℂ] F) (b : ContDiffAt ℝ ∞ y t) :
    ContDiffAt ℝ ∞ (fun x => l (y x)) t :=
  (l.restrictScalars ℝ).contDiff.contDiffAt.comp t b

theorem apply_smooth {l : ℝ → E →L[ℂ] F} (a : ContDiffAt ℝ ∞ l t)
    (b : ContDiffAt ℝ ∞ y t) : ContDiffAt ℝ ∞ (fun x => l x (y x)) t :=
  ((ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℝ).contDiff.contDiffAt.comp t a).clm_apply b

def changeBy (k t : ℝ) := exp (k*t)-1

theorem change_smooth (k : ℝ) : ContDiff ℝ ∞ (changeBy k) := by unfold changeBy; fun_prop

theorem change_jet (k : ℝ) (i : ℕ) :
    iteratedDeriv i (changeBy k) 0 = if i=0 then 0 else k^i := by
  unfold changeBy
  rw [iteratedDeriv_fun_sub (by fun_prop) contDiffAt_const,
    iteratedDeriv_exp_const_mul,iteratedDeriv_const]
  by_cases h : i=0 <;> simp [h]

def interaction (l : E →L[ℂ] F) (k : ℝ) (y : ℝ → E) (n : ℕ) :=
  ∑ i ∈ Finset.range n, n.choose (i+1) •
    (k^(i+1) • l (iteratedDeriv (n-(i+1)) y 0))

theorem interaction_eq (l : E →L[ℂ] F) (k : ℝ)
    (b : ContDiffAt ℝ ∞ y 0) (n : ℕ) :
    iteratedDeriv n (fun x => changeBy k x • l (y x)) 0 = interaction l k y n := by
  rw [smul_jet (change_smooth k).contDiffAt (map_smooth l b),Finset.sum_range_succ']
  simp only [change_jet,Nat.succ_ne_zero,if_false,if_true,zero_smul,smul_zero,add_zero,
    map_jet l b,interaction]

end

/-! ## Logarithmic variation on an open set of invertible operators -/

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}
variable {w : ℂ} {s : State} {f : Data}
variable {c : Chart}
variable {z : ℝ → Data} {y : ℝ → State} {t : ℝ}

def linear (d : ℝ) : Operator := (d:ℂ) • firstOp
def quadratic (d : ℝ) : Operator := (d:ℂ)^2 • secondOp
def path (d : ℝ) (t : ℝ) : ℂ := ↑(d*exp t)
def response (d : ℝ) (w : ℂ) (z : ℝ → Data) (t : ℝ) := inverse (path d t) w (z t)

@[simp] theorem path_zero (d : ℝ) : path d 0 = ↑d := by simp [path]

theorem path_pair (d : ℝ) (w : ℂ) :
    ContDiff ℝ ∞ (fun t => (path d t,w)) := by
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Real.contDiff_exp)).prodMk
    contDiff_const

theorem system_path (d : ℝ) (w : ℂ) (t : ℝ) :
    system (path d t) w = system d w +
      changeBy 1 t • linear d + changeBy 2 t • quadratic d := by
  unfold system path changeBy linear quadratic
  have e (x : ℝ) (A : Operator) : x • A = (x:ℂ) • A := (Complex.coe_smul x A).symm
  rw [pencil_affine,pencil_affine,e,e,
    smul_smul,smul_smul,one_mul,two_mul,exp_add]
  push_cast
  module

namespace Params
variable (a : Params d w)
include a

theorem response_smooth (h : ContDiffAt ℝ ∞ z 0) :
    ContDiffAt ℝ ∞ (response d w z) 0 := by
  have b : ContDiffAt ℝ ∞ (Function.uncurry inverse) (path d 0,w) := by
    rw [path_zero]
    exact a.smooth.restrict_scalars ℝ
  exact apply_smooth (b.comp (f:=fun t => (path d t,w)) 0 (path_pair d w).contDiffAt) h

theorem nearby : ∀ᶠ t in 𝓝 0, (system (path d t) w).IsInvertible := by
  have b : ContinuousAt (Function.uncurry system) (path d 0,w) := by
    rw [path_zero]
    exact (system_smooth d a.freq_ne).continuousAt
  have e : IsOpen {l : Operator | l.IsInvertible} := ContinuousLinearEquiv.isOpen
  have c : (system (path d 0) w).IsInvertible := by rw [path_zero]; exact a.invertible
  exact (b.comp (f:=fun t => (path d t,w)) (path_pair d w).continuous.continuousAt)
    (e.mem_nhds c)

theorem nearby_eq (z : ℝ → Data) :
    (fun t => system (path d t) w (response d w z t)) =ᶠ[𝓝 0] z := by
  filter_upwards [a.nearby] with t h
  obtain ⟨e,b⟩ := h
  unfold response inverse
  rw [←b,ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply (z t)

end Params

end

/-! ## A triangular system of equations for all derivatives with moving data -/

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}
variable {w : ℂ} {s : State} {f : Data}
variable {c : Chart}
variable {z : ℝ → Data} {y : ℝ → State}

theorem equation_jet (d : ℝ) (w : ℂ) (h : ContDiffAt ℝ ∞ y 0)
    (e : (fun t => system (path d t) w (y t)) =ᶠ[𝓝 0] z) (n : ℕ) :
    system d w (iteratedDeriv n y 0) = iteratedDeriv n z 0 -
      interaction (linear d) 1 y n - interaction (quadratic d) 2 y n := by
  have l (k : ℝ) (A : Operator) :
      ContDiffAt ℝ ∞ (fun x => changeBy k x • A (y x)) 0 :=
    (change_smooth k).contDiffAt.smul (map_smooth A h)
  have i := map_smooth (system d w) h
  have j := l 1 (linear d)
  have k := l 2 (quadratic d)
  have p : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have a := e.iteratedDeriv_eq n
  simp only [system_path,add_apply,smul_apply] at a
  rw [iteratedDeriv_fun_add ((i.add j).of_le p) (k.of_le p),
    iteratedDeriv_fun_add (i.of_le p) (j.of_le p),
    map_jet _ h,interaction_eq _ _ h,interaction_eq _ _ h] at a
  rw [←a]
  abel

theorem Params.log_equation (a : Params d w) (h : ContDiffAt ℝ ∞ z 0) (n : ℕ) :
    system d w (iteratedDeriv n (response d w z) 0) = iteratedDeriv n z 0 -
      interaction (linear d) 1 (response d w z) n -
      interaction (quadratic d) 2 (response d w z) n :=
  equation_jet d w (a.response_smooth h) (a.nearby_eq z) n

end

end MovingDensity

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingDensity.interaction_eq
#print axioms MigrationGeometry.Carrier.MovingDensity.system_path
#print axioms MigrationGeometry.Carrier.MovingDensity.Params.nearby_eq
#print axioms MigrationGeometry.Carrier.MovingDensity.Params.response_smooth
#print axioms MigrationGeometry.Carrier.MovingDensity.Params.log_equation
