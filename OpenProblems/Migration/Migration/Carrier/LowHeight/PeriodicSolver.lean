import Migration.Carrier.SpectralData.HighSolutionOperator

/-! # The periodic inverse for the scalar height equation with the two Neumann conditions -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LowHeight

section
open MigrationGeometry.Density TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
open Damped

theorem cancel_damp (a : ℂ) (x : ℝ) : damp (-a) x*damp a x=1 := by
  rw [damp,damp,← Complex.exp_add]
  ring_nf
  exact Complex.exp_zero

theorem shift_damp (a : ℂ) (x y : ℝ) : damp a (x+y)=damp a x*damp a y := by
  rw [damp,damp,damp,Complex.ofReal_add,mul_add,Complex.exp_add]

theorem no_kernel (p : w.re=1/2) (e : a^2= -(w+1)) : damp a (2*π)≠1 := by
  have r (b : ℂ) (y : b^2= -(w+1)) (u : 0≤b.re) : damp b (2*π)≠1 := by
    have f : 1/2≤‖damp b (2*π)-1‖ := gap p y u
    intro h
    rw [h,sub_self,norm_zero] at f
    norm_num at f
  by_cases b : 0≤a.re
  · exact r a e b
  intro h
  apply r (-a) (by rw [neg_sq,e]) (by rw [Complex.neg_re]; linarith)
  simpa only [h,mul_one] using cancel_damp a (2*π)

theorem first_order (p : w.re=1/2) (e : a^2= -(w+1))
    (c : Continuous f) (h : Function.Periodic f (2*π)) :
    ∃ y : ℝ → ℂ, Function.Periodic y (2*π) ∧
      ∀ x, HasDerivAt y (a*y x+f x) x := by
  let P := 2*π
  let g (x : ℝ) := damp a x*f x
  let I (x : ℝ) := ∫ u in (0:ℝ)..x, g u
  let b := I P/(damp a P-1)
  have gc : Continuous g := (continuous_iff_continuousAt.mpr fun x =>
    (ddamp a x).continuousAt).mul c
  have j (x : ℝ) : HasDerivAt I (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (gc.intervalIntegrable _ _)
      gc.stronglyMeasurable.stronglyMeasurableAtFilter gc.continuousAt
  have i : I P=b*(damp a P-1) := (div_mul_cancel₀ _ (sub_ne_zero.mpr (no_kernel p e))).symm
  let H (x : ℝ) := b+I (P+x)-damp a P*(b+I x)
  have d (x : ℝ) : HasDerivAt H 0 x := by
    have v : g (P+x)-damp a P*g x=0 := by
      have k : f (P+x)=f x := by rw [add_comm]; exact h x
      unfold g
      rw [k,shift_damp,mul_assoc,sub_self]
    exact v ▸ (((j (P+x)).comp_const_add P x).const_add b).sub
      (((j x).const_add b).const_mul (damp a P))
  have m (x : ℝ) : H x=0 := by
    rw [is_const_of_deriv_eq_zero (fun u => (d u).differentiableAt)
      (fun u => (d u).deriv) x 0]
    have v : I 0=0 := by simp [I]
    unfold H
    rw [add_zero,v,add_zero,i]
    ring
  refine ⟨fun x => damp (-a) x*(b+I x),?_,?_⟩
  · intro x
    have y : b+I (P+x)=damp a P*(b+I x) := sub_eq_zero.mp (m x)
    change damp (-a) (x+P)*(b+I (x+P))=_
    rw [shift_damp,add_comm x P,y,mul_assoc,←mul_assoc (damp (-a) P),cancel_damp,one_mul]
  intro x
  have u := (ddamp (-a) x).mul ((j x).const_add b)
  convert u using 1 <;> try rfl
  unfold g
  rw [←mul_assoc (damp (-a) x) (damp a x),cancel_damp]
  ring

end

/-! ## Periodic Helmholtz inversion and stability in the uniform spatial norm -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}

structure Resolves (η : ℝ) (f y z : ℝ → ℂ) : Prop where
  py : Function.Periodic y (2*π)
  pz : Function.Periodic z (2*π)
  dy : ∀ q, HasDerivAt y (z q) q
  dz : ∀ q, HasDerivAt z (f q-(frequency η+1)*y q) q

theorem periodic_solution (c : Continuous f) (p : Function.Periodic f (2*π)) (η : ℝ) :
    ∃ y z, Resolves η f y z := by
  obtain ⟨a,e⟩ := Root.choose (-(frequency η+1))
  obtain ⟨g,i,d⟩ := first_order (frequency_line η) e c p
  have j : Continuous g := continuous_iff_continuousAt.mpr fun x => (d x).continuousAt
  obtain ⟨y,k,v⟩ := first_order (frequency_line η) (a:=-a) (by rw [neg_sq,e]) j i
  refine ⟨y,fun x => -a*y x+g x,k,?_,v,?_⟩
  · intro x
    simp only [k x,i x]
  intro x
  convert ((v x).const_mul (-a)).add (d x) using 1 <;> try rfl
  linear_combination -y x*e

namespace Resolves

variable {Y Z : ℝ → ℂ}

theorem cy (s : Resolves η f y z) : Continuous y :=
  continuous_iff_continuousAt.mpr fun x => (s.dy x).continuousAt

theorem cz (s : Resolves η f y z) : Continuous z :=
  continuous_iff_continuousAt.mpr fun x => (s.dz x).continuousAt

theorem constant_bound (s : Resolves η f y z) (p : 0≤A) (e : ∀ q, ‖f q‖≤A) (q : ℝ) :
    μ η*‖y q‖+‖z q‖ ≤ 132*A := by
  have v (x : ℝ) : HasDerivAt (fun _ : ℝ => (0:ℝ)) 0 x := hasDerivAt_const _ _
  have m := Damped.helmholtz (frequency_line η) (μ:=μ η) (by rw [frequency_axis,μ_sq])
    (φ:=fun _ => 0) (ψ:=fun _ => 0) (C:=0) p s.py s.pz s.dy s.dz v (by simp)
    (fun x => by rw [add_zero]; exact (e x).trans (le_mul_of_one_le_left p (μ_ge_one η))) q
  simpa only [mul_zero,zero_add] using m

theorem difference (s : Resolves η f y z) (v : Resolves ξ g Y Z) :
    Resolves η (fun q => f q-g q+(frequency ξ-frequency η)*Y q)
      (fun q => y q-Y q) (fun q => z q-Z q) := by
  refine ⟨s.py.sub v.py,s.pz.sub v.pz,fun q => (s.dy q).sub (v.dy q),fun q => ?_⟩
  convert (s.dz q).sub (v.dz q) using 1 <;> try rfl
  ring

theorem unique (s : Resolves η f y z) (v : Resolves η f Y Z) : y=Y ∧ z=Z := by
  have e (q : ℝ) := (s.difference v).constant_bound le_rfl (by simp) q
  have h (q : ℝ) : ‖y q-Y q‖+‖z q-Z q‖ ≤ 0 := by
    simpa only [mul_zero] using (add_le_add_left (le_mul_of_one_le_left
      (norm_nonneg _) (μ_ge_one η)) _).trans (e q)
  exact ⟨funext fun q => sub_eq_zero.mp (norm_le_zero_iff.mp
    (by linarith [h q,norm_nonneg (z q-Z q)])),funext fun q =>
    sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith [h q,norm_nonneg (y q-Y q)]))⟩

end Resolves

end

/-! ## Reflection, Neumann boundary conditions, and the single-peak estimate -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {Y Z : ℝ → ℂ}

theorem reflect_period (p : Function.Periodic y (2*π)) :
    Function.Periodic (fun x => y (π-x)) (2*π) := by
  intro q
  dsimp only
  rw [show π-(q+2*π)=π-q-2*π by ring,p.sub_eq]

theorem reflect_deriv {v : ℂ} (h : HasDerivAt y v (π-q)) :
    HasDerivAt (fun x => y (π-x)) (-v) q := by
  convert h.scomp q ((hasDerivAt_id' q).const_sub π) using 1 <;> try rfl
  simp

namespace Resolves

theorem reflect (s : Resolves η f y z) (h : Parity 1 f) :
    Resolves η f (fun x => y (π-x)) (fun x => -z (π-x)) := by
  refine ⟨reflect_period s.py,fun q => congrArg Neg.neg (reflect_period s.pz q),
    fun q => reflect_deriv (s.dy _),fun q => ?_⟩
  simpa only [h.flip q,one_mul,neg_neg] using! (reflect_deriv (s.dz (π-q))).neg

theorem parity (s : Resolves η f y z) (h : Parity 1 f) :
    Parity 1 y ∧ Parity (-1) z := by
  obtain ⟨a,b⟩ := (s.reflect h).unique s
  refine ⟨⟨s.py,fun q => (congrFun a q).trans (one_mul _).symm⟩,s.pz,fun q => ?_⟩
  have w : -z (π-q)=z q := congrFun b q
  rw [←w,neg_one_mul,neg_neg]

theorem neumann (s : Resolves η f y z) (h : Parity 1 f) :
    z (π/2)=0 ∧ z (-(π/2))=0 := by
  have a := (s.parity h).2.flip (π/2)
  have b := (s.parity h).2.flip (-(π/2))
  rw [show π-π/2=π/2 by ring,neg_one_mul] at a
  rw [show π- -(π/2)= -(π/2)+2*π by ring,s.pz _,neg_one_mul] at b
  exact ⟨by linear_combination a/2,by linear_combination b/2⟩

theorem linear (s : Resolves η f y z) (v : Resolves η g Y Z) (a : ℂ) :
    Resolves η (fun q => a*f q+g q) (fun q => a*y q+Y q) (fun q => a*z q+Z q) := by
  refine ⟨fun q => by simp only [s.py q,v.py q],fun q => by simp only [s.pz q,v.pz q],
    fun q => ((s.dy q).const_mul a).add (v.dy q),fun q => ?_⟩
  convert ((s.dz q).const_mul a).add (v.dz q) using 1 <;> try rfl
  ring

theorem estimate (s : Resolves η f y z) (p : 0<δ) (r : δ≤1/2) (b : 0≤K)
    (v : ∀ q, ‖f q‖≤K*(μ η+1/R δ q)) (q : ℝ) :
    μ η*‖y q‖+‖z q‖ ≤ 560*Peaks.cost δ*K := by
  have e := Peaks.estimate (frequency_line η) (μ:=μ η) (by rw [μ_sq,frequency_axis])
    (μ_ge_one η) p r b (le_refl 0) s.py s.pz s.dy s.dz
    (fun x => by simpa only [zero_mul,add_zero,R] using! v x) q
  simpa only [add_zero,mul_assoc] using e

end Resolves

end

/-! ## A single frequency solution operator fixed by uniqueness -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {Y Z : ℝ → ℂ}

def responseAt (η : ℝ) (f : ℝ → ℂ) : (ℝ → ℂ) × (ℝ → ℂ) :=
  Classical.epsilon (fun x => Resolves η f x.1 x.2)

theorem response_at (c : Continuous f) (p : Function.Periodic f (2*π)) (η : ℝ) :
    Resolves η f (responseAt η f).1 (responseAt η f).2 := by
  obtain ⟨y,z,h⟩ := periodic_solution c p η
  exact Classical.epsilon_spec (p:=fun x : (ℝ → ℂ) × (ℝ → ℂ) => Resolves η f x.1 x.2)
    ⟨(y,z),h⟩

theorem response_unique (s : Resolves η f y z) :
    (responseAt η f).1=y ∧ (responseAt η f).2=z := by
  have h : Resolves η f (responseAt η f).1 (responseAt η f).2 :=
    Classical.epsilon_spec (p:=fun x : (ℝ → ℂ) × (ℝ → ℂ) => Resolves η f x.1 x.2)
      ⟨(y,z),s⟩
  exact h.unique s

def ordinate (U : ℝ → ℝ → ℂ) (η : ℝ) := (responseAt η (U η)).1
def slope (U : ℝ → ℝ → ℂ) (η : ℝ) := (responseAt η (U η)).2

structure Input (U : ℝ → ℝ → ℂ) : Prop where
  joint : Continuous (Function.uncurry U)
  parity : ∀ η, Parity 1 (U η)

namespace Input

theorem section_cont (v : Input U) (η : ℝ) : Continuous (U η) :=
  v.joint.comp (continuous_const.prodMk continuous_id)

theorem solves (v : Input U) (η : ℝ) :
    Resolves η (U η) (ordinate U η) (slope U η) :=
  response_at (v.section_cont η) (v.parity η).per η

theorem map (v : Input U) (u : Input V) (a : ℂ) (η : ℝ) :
    ordinate (fun ξ q => a*U ξ q+V ξ q) η = (fun q => a*ordinate U η q+ordinate V η q) ∧
    slope (fun ξ q => a*U ξ q+V ξ q) η = (fun q => a*slope U η q+slope V η q) :=
  response_unique ((v.solves η).linear (u.solves η) a)

end Input

end

end LowHeight

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LowHeight.no_kernel
#print axioms MigrationGeometry.Carrier.LowHeight.first_order
#print axioms MigrationGeometry.Carrier.LowHeight.periodic_solution
#print axioms MigrationGeometry.Carrier.LowHeight.Resolves.constant_bound
#print axioms MigrationGeometry.Carrier.LowHeight.Resolves.difference
#print axioms MigrationGeometry.Carrier.LowHeight.Resolves.unique
#print axioms MigrationGeometry.Carrier.LowHeight.Resolves.parity
#print axioms MigrationGeometry.Carrier.LowHeight.Resolves.neumann
#print axioms MigrationGeometry.Carrier.LowHeight.Resolves.linear
#print axioms MigrationGeometry.Carrier.LowHeight.Resolves.estimate
#print axioms MigrationGeometry.Carrier.LowHeight.response_at
#print axioms MigrationGeometry.Carrier.LowHeight.response_unique
#print axioms MigrationGeometry.Carrier.LowHeight.Input.solves
#print axioms MigrationGeometry.Carrier.LowHeight.Input.map
