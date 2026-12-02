import SolitonClassification.PhysicalCurvatureRadius
import SolitonClassification.FiniteTurnBound
import SolitonClassification.PhysicalDiskLift
import SolitonClassification.TurnBoundaryGerm
import SolitonClassification.VerticalTurningIntegral

noncomputable section
open Complex Metric Set Filter MeasureTheory
open scoped Topology
namespace ClosedSimilarity.CurvatureStrip
open ComplexStress

theorem real_center_ball_subset_strip (t R : ℝ) : ball (t:ℂ) R ⊆ strip R := by
  intro z hz
  change |z.im| < R
  have rat := Complex.abs_im_le_norm (z-(t:ℂ))
  simp only [sub_im,ofReal_im,sub_zero] at rat
  exact rat.trans_lt (by simpa only [mem_ball,dist_eq_norm] using hz)

def VerticalTurnEscape (k : ℝ → ℝ) (L : ℝ) : Prop :=
  ∃(R t : ℝ) (f : ℂ → ℂ), R=sSup (widths k) ∧ 0<R ∧ R<2*L ∧ t∈Icc 0 L ∧
    Represents k R f ∧ AnalyticOnNhd ℂ f (strip R) ∧
    ∀B : ℝ, ∃y∈Ico 0 R, B < |∫ u in (0:ℝ)..y, (f (⟨t,u⟩:ℂ)).re|

/-- At a non-meromorphic strip obstruction the signed accumulated real
curvature on the vertical radius has unbounded absolute value. -/
theorem vertical_turn_escape_of_located {a b L : ℝ} (p : PeriodicSupportProfile a b L)
    (bd : LocatedBoundary p.k L (2*L)) : VerticalTurnEscape p.k L := by
  obtain ⟨R,t,f,eq,hr,rt,ht,rep,hol,bad⟩:=bd
  refine ⟨R,t,f,eq,hr,rt,ht,rep,hol,fun B => ?_⟩
  have af:=hol.mono (real_center_ball_subset_strip t R)
  obtain ⟨Y,θ,sy,agree,zero,dt⟩:=physical_disk_lift p t hr af (Eventually.of_forall rep.trace)
  by_contra! cap
  have bounded := state_bound_of_finite_turn (upperVertical_convex t R) (upperVertical_center t hr)
    (upperVertical_norm_sub t R) (fun z hz => sy.derivative z (upperVertical_subset_ball t R hz))
    (fun z hz => by
      rw [agree z (upperVertical_subset_ball t R hz)]
      exact dt z (upperVertical_subset_ball t R hz))
    (B:=B) (fun z hz => by
      have pt : (⟨t,z.im⟩:ℂ) = z := Complex.ext hz.1.symm rfl
      have form:=vertical_turn_integral (y:=z.im) (by rw [abs_of_nonneg hz.2.1]; exact hz.2.2)
        af.continuousOn zero dt
      rw [←pt,form]
      exact cap z.im hz.2)
  obtain ⟨g,ag,matchG⟩:=holomorphic_germ_of_bounded_vertical_state hr t sy
    (fun z hz => agree z hz) hol bounded
  exact bad _ (Or.inl rfl) ⟨g,ag.meromorphicAt,matchG⟩

end ClosedSimilarity.CurvatureStrip
namespace ClosedSimilarity.ClosedUnitFrenetCurve
open CurvatureStrip MeromorphicCurvature

theorem vertical_turn_escape_of_no_global_trace (c : ClosedUnitFrenetCurve) (a b vx vy : ℝ)
    (law : ∀s,c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+
      vx*c.ty s-vy*c.tx s) (no : ¬GlobalMeromorphicTrace c.k) : VerticalTurnEscape c.k c.period := by
  obtain ⟨p,hk⟩:=c.exists_centered_profile_with_curvature a b vx vy law
  have bd:=c.located_boundary_two_periods a b vx vy law no
  rw [←hk] at bd ⊢
  exact vertical_turn_escape_of_located p bd

end ClosedSimilarity.ClosedUnitFrenetCurve
namespace SolitonClassification.Rotating.IntegerTarget.Physical
open ClosedSimilarity ClosedSimilarity.CurvatureStrip

theorem exists_two_crossing_vertical_turn_escape :
    ∃P:Seed, DoublePointEvolution P ∧ VerticalTurnEscape P.I.k P.L := by
  obtain ⟨P,ev⟩:=exists_primitive_two_double_point_evolution
  obtain ⟨c,_,_,ck,per,law⟩:=P.exists_frenet_data
  refine ⟨P,ev,?_⟩
  rw [←ck,←per]
  apply c.vertical_turn_escape_of_no_global_trace 1 P.b 0 0 law
  rw [ck]
  exact genuinely_rotating_curvature_not_meromorphic ev.evolution

end SolitonClassification.Rotating.IntegerTarget.Physical
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.vertical_turn_escape_of_no_global_trace
#print axioms SolitonClassification.Rotating.IntegerTarget.Physical.exists_two_crossing_vertical_turn_escape
