import SolitonClassification.ContinuationLogSheet
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.UnitInterval
import Mathlib.Data.Fintype.Pigeonhole

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Complex Set Filter Function Metric
open scoped Topology unitInterval
namespace ClosedSimilarity.CurvatureContinuation

def logDisk (R:ℝ) := {z:ℂ | ‖Complex.exp z‖<R}

theorem logDisk_open (R:ℝ) : IsOpen (logDisk R) :=
  isOpen_lt Complex.continuous_exp.norm continuous_const

theorem logDisk_convex {R:ℝ} (hr:0<R) : Convex ℝ (logDisk R) := by
  have eq : logDisk R={z:ℂ | z.re<Real.log R} := by
    ext z
    change ‖Complex.exp z‖<R ↔ _
    rw [Complex.norm_exp,←Real.lt_log_iff_exp_lt hr]
    rfl
  rw [eq]
  exact convex_halfSpace_lt Complex.reLm.isLinear _

theorem exp_nat_turn (n:ℕ) : Complex.exp ((n:ℂ)*turn)=1 := by
  exact (Complex.exp_eq_exp_iff_exists_int.mpr ⟨(n:ℤ),by simp [turn]⟩).trans Complex.exp_zero

theorem shifted_norm (z:ℂ) (t:ℝ) : ‖Complex.exp (z+(t:ℂ)*turn)‖=‖Complex.exp z‖ := by
  simp [Complex.norm_exp,turn,Complex.add_re,Complex.mul_re,Complex.mul_im]

def windingEnds {E:Type*} [TopologicalSpace E] (p:E→ℂ) (x y:ℂ) (e:E) : Set E :=
  {h | ∃ (n:ℕ) (γ:C(I,E)),γ 0=e ∧ γ 1=h ∧
    ∀t:I,p (γ t)=x+(y-x)*Complex.exp (((n:ℂ)*(t:ℝ))*turn)}

theorem windingEnds_subset_fiber {E:Type*} [TopologicalSpace E] (p:E→ℂ) (x y:ℂ) (e:E) :
    windingEnds p x y e⊆p ⁻¹' {y} := by
  rintro h ⟨n,γ,_,rfl,over⟩
  have ht:=over 1
  simpa [exp_nat_turn] using ht

/-- Finite fibers are a sufficient special case. The general construction
uses only finiteness of the endpoints of the explicit lifted winding loops. -/
theorem finite_windingEnds_of_finite_fiber {E:Type*} [TopologicalSpace E]
    {p:E→ℂ} {y:ℂ} (fin:(p ⁻¹' {y}).Finite) (x:ℂ) (e:E) : (windingEnds p x y e).Finite :=
  fin.subset (windingEnds_subset_fiber p x y e)

def windingTrack {R:ℝ} (z:logDisk R) (n:ℕ) (t:I) : logDisk R :=
  ⟨z.1+((n:ℂ)*(t:ℝ))*turn,by
    change ‖Complex.exp _‖<R
    have eq:((n:ℂ)*(t:ℝ))=(((n:ℝ)*(t:ℝ):ℝ):ℂ) := by push_cast;rfl
    rw [eq,shifted_norm]
    exact z.2⟩

theorem windingTrack_continuous {R:ℝ} (z:logDisk R) (n:ℕ) : Continuous (windingTrack z n) := by
  apply Continuous.subtype_mk
  change Continuous (fun t:I=>z.1+((n:ℂ)*(t:ℝ))*turn)
  fun_prop

theorem windingTrack_zero {R:ℝ} (z:logDisk R) (n:ℕ) : windingTrack z n 0=z := by
  apply Subtype.ext
  simp [windingTrack]

theorem windingTrack_one {R:ℝ} (z:logDisk R) (n:ℕ) :
    (windingTrack z n 1:ℂ)=(z:ℂ)+(n:ℂ)*turn := by simp [windingTrack]

theorem winding_pigeonhole {E:Type*} {s:Set E} (fin:s.Finite) (h:ℕ→E) (mem:∀n,h n∈s) :
    ∃i j:ℕ,i<j ∧ h i=h j := by
  let : Finite s := fin.to_subtype
  obtain ⟨i,j,ne,eq⟩:=Finite.exists_ne_map_eq_of_infinite (fun n:ℕ=>(⟨h n,mem n⟩:s))
  have e:=congrArg Subtype.val eq
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact ⟨i,j,lt,e⟩
  · exact ⟨j,i,gt,e.symm⟩

#print axioms finite_windingEnds_of_finite_fiber
#print axioms winding_pigeonhole
end ClosedSimilarity.CurvatureContinuation
