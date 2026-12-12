import LengthGrowth.ActualFlow.SeedResponse
import LengthGrowth.ActualFlow.SeedPosition

/-! The first iterate from the zero perturbation on the entire forward
time interval. The length, forcing and output bounds are simultaneous.
The nonlinear position constraint is imposed without linearization. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching

open Edge Corrector

structure FirstCorrection (a : Profile) (R η K M N ρ D F J : ℝ) where
  w : ℝ → ℝ
  v : ℝ → ℝ
  C : ℝ
  modes : Modes R M N a.w η w v
  center : |C| ≤ 3+D
  P : Response a R η C K (R*ρ) (truncated a R) w v
  g : Forcing
  load : Reads g (seedForce a R η)
  size : ‖g‖^2 ≤ F * Real.exp (-(1/64)*R)
  reserve : Real.sqrt R * ‖g‖ ≤ ρ / (2*R)
  admissible : smallForce R (R*ρ) g
  turns : (∫ x in (0:ℝ)..R, P.initialK g x) = (∫ x in (0:ℝ)..R, truncated a R x)
  closes : position R (P.initialK g) = 0
  loop : Nonempty (InitialLoop R (P.initialK g))
  bound : ∀ t, ‖P.Y g‖ + ‖P.U g t‖ + ‖P.z g‖ / Real.sqrt R ≤
    2*K*(Real.sqrt F+1) * Real.exp (-(1/128)*R)
  start : firstLength a R 0 = 0
  rate : ∀ t, HasDerivAt (firstLength a R) (lengthRate a (lengthAt R a.w t) 0 0) t
  length : ∀ t, 0 ≤ t → |firstLength a R t| ≤ J * Real.exp (-(1/128)*R)
  small : J * Real.exp (-(1/128)*R) ≤ 1/2

theorem first_correction :
    ∃ a : Profile, Matching.Front a ∧ 0 < a.w ∧ a.w < 1/8 ∧
      B a.k = 0 ∧ a.k 0 = 0 ∧ deriv (deriv a.k) 0 = 0 ∧
      ∀ ε : ℝ, 0 < ε → ∃ η K M N ρ D F J : ℝ, 0 < η ∧ η < ε ∧ η < a.w/256 ∧
        η < 1/8 ∧ 0 < K ∧ 0 ≤ M ∧ 0 ≤ N ∧ 0 < ρ ∧ 0 ≤ D ∧ 0 < F ∧ 0 < J ∧
        ∀ᶠ R : ℝ in atTop, 2 ≤ R ∧ Nonempty (FirstCorrection a R η K M N ρ D F J) := by
  obtain ⟨a,ha,hw,hw',he,h₀,h₂,hi⟩ := disk_closed_initial
  obtain ⟨F,hF,hf⟩ := seed_load ha hw
  obtain ⟨J,hJ,hj⟩ := firstLength_bound ha hw
  refine ⟨a,ha,hw,hw',he,h₀,h₂,fun ε hε => ?_⟩
  obtain ⟨η,K,M,N,ρ,D,hp,hu,hη,hK,hM,hN,hρ,hD,ht⟩ :=
    hi (min ε (a.w/256)) (lt_min hε (by positivity))
  obtain ⟨hε',hω⟩ := lt_min_iff.mp hu
  refine ⟨η,K,M,N,ρ,D,F,J,hp,hε',hω,hη,hK,hM,hN,hρ,hD,hF,hJ,?_⟩
  filter_upwards [ht,seed_small hF hρ,seed_position ha,seed_length_small hJ,
    eventually_ge_atTop (2:ℝ)] with R h hs hq hl hr
  obtain ⟨hR,_,w,v,C,m,hC,⟨P⟩⟩ := h
  obtain ⟨g,hg,hg'⟩ := hf R hR η hω.le
  have had : smallForce R (R*ρ) g := (uniform_force hR ρ g).mpr
    ((hs g hg).trans (div_le_div_of_nonneg_left hρ.le (by norm_num) (by linarith)))
  obtain ⟨hu',hloop⟩ := P.realize hR ((truncated_cont a R).intervalIntegrable 0 R) g had
  exact ⟨hr,⟨⟨w,v,C,m,hC,P,g,hg',hg,hs g hg,had,hu',(P.closes g had).2.2,hloop,
    P.seed_bound hR hK hF had hg hq,firstLength_zero a R,firstLength_deriv hw hR,
    hj R hR,hl⟩⟩⟩

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.first_correction
