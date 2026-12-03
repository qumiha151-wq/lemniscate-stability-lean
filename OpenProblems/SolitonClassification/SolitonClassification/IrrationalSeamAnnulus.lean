import SolitonClassification.RationalSeamAnnulusLimit
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section
open Set Metric Complex ClosedSimilarity.SixfoldSector
namespace ClosedSimilarity.SeamAnnulus

theorem circle_in_irrational_orbit_closure {z : ℝ → ℂ} {P γ : ℝ}
    (step : ∀s,z (s+P)=phase γ*z s) (irr : Irrational (γ/(2*Real.pi))) (s : ℝ)
    {w : ℂ} (rad : ‖w‖=‖z s‖) : w∈closure (range z) := by
  let Q:=2*Real.pi
  let f (x : AddCircle Q) : ℂ := ((AddCircle.homeomorphCircle' x:Circle):ℂ)*z s
  have fc : Continuous f := (continuous_subtype_val.comp AddCircle.homeomorphCircle'.continuous).mul
    continuous_const
  have realValue (v : ℝ) : f (v:AddCircle Q)=phase v*z s := by rfl
  let orbit (n : ℤ) : AddCircle Q := n • (γ:AddCircle Q)
  have dense : DenseRange orbit := AddCircle.denseRange_zsmul_coe_iff.mpr irr
  have inc : range orbit⊆f ⁻¹' closure (range z) := by
    rintro _ ⟨n,rfl⟩
    change f (n • (γ:AddCircle Q))∈closure (range z)
    rw [←AddCircle.coe_zsmul,zsmul_eq_mul,realValue]
    exact subset_closure ⟨s+(n:ℝ)*P,integer_rotated_translate step n s⟩
  obtain ⟨θ,rfl⟩:=phase_of_same_radius rad
  rw [←realValue]
  apply closure_minimal inc (isClosed_closure.preimage fc)
  rw [dense.closure_range]
  trivial

theorem closure_eq_annulus_of_irrational_seam {z : ℝ → ℂ} {P γ a b : ℝ}
    (step : ∀s,z (s+P)=phase γ*z s) (irr : Irrational (γ/(2*Real.pi)))
    (inside : range z⊆annulus a b) (sweep : ∀r∈Icc a b,∃s,‖z s‖=r) :
    closure (range z)=annulus a b := by
  apply le_antisymm
  · exact closure_minimal inside (isClosed_Icc.preimage continuous_norm)
  · intro w hw
    obtain ⟨s,h⟩:=sweep ‖w‖ hw
    exact circle_in_irrational_orbit_closure step irr s h.symm

/-- The first compact arc determines the limiting annulus, even when both radial
extrema are interior points of that arc. -/
theorem irrational_half_arc_annulus {z : ℝ → ℂ} {T γ : ℝ} (Tpos : 0<T)
    (step : ∀s,z (s+2*T)=phase γ*z s) (reflect : ∀s,‖z (-s)‖=‖z s‖)
    (irr : Irrational (γ/(2*Real.pi))) (c : ContinuousOn z (Icc 0 T)) :
    ∃s∈Icc 0 T,∃t∈Icc 0 T, ‖z s‖≤‖z t‖ ∧ closure (range z)=annulus ‖z s‖ ‖z t‖ := by
  have ne : (Icc 0 T).Nonempty := ⟨0,le_rfl,Tpos.le⟩
  obtain ⟨s,hs,low⟩:=isCompact_Icc.exists_isMinOn ne c.norm
  obtain ⟨t,ht,high⟩:=isCompact_Icc.exists_isMaxOn ne c.norm
  have bound (v : ℝ) (hv : v∈Icc 0 T) : ‖z v‖∈Icc ‖z s‖ ‖z t‖ :=
    ⟨isMinOn_iff.mp low _ hv,isMaxOn_iff.mp high _ hv⟩
  refine ⟨s,hs,t,ht,(bound t ht).1,closure_eq_annulus_of_irrational_seam step irr
    (full_radial_bounds Tpos step reflect bound) ?_⟩
  intro r hr
  obtain ⟨x,_,e⟩:=isPreconnected_Icc.intermediate_value hs ht c.norm hr
  exact ⟨x,e⟩

end ClosedSimilarity.SeamAnnulus
#print axioms ClosedSimilarity.SeamAnnulus.closure_eq_annulus_of_irrational_seam
#print axioms ClosedSimilarity.SeamAnnulus.irrational_half_arc_annulus
