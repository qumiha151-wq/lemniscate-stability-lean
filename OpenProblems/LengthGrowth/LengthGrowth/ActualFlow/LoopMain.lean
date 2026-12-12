import LengthGrowth.ActualFlow.LoopInitial
import LengthGrowth.ActualFlow.ChordMain

/-! Reconstruct actual initial curves from the same trace used by the
reference solution. In particular this applies at zero forcing. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

open Matching Quarter Corrector

variable {a : Profile} {R η C K ρ : ℝ} {k w v : ℝ → ℝ}

def Response.initialK (P : Response a R η C K ρ k w v) (g : Forcing) : ℝ → ℝ :=
  k + startFn R a.w C w v (P.U g 0) (P.z g)

theorem Response.realize (P : Response a R η C K ρ k w v)
    (hR : 1 ≤ R) (hk : IntervalIntegrable k volume 0 R) (g : Forcing) (hg : smallForce R ρ g) :
    (∫ x in (0:ℝ)..R, P.initialK g x) = (∫ x in (0:ℝ)..R, k x) ∧
    Nonempty (InitialLoop R (P.initialK g)) := by
  obtain ⟨hf,ht,hq⟩ := P.closes g hg
  exact ⟨ht,initial_loop hR (hk.add hf) hq⟩

theorem initial_family :
    ∃ a : Profile, Matching.Front a ∧ 0 < a.w ∧ a.w < 1/8 ∧
      B a.k = 0 ∧ a.k 0 = 0 ∧ deriv (deriv a.k) 0 = 0 ∧
      ∀ ε : ℝ, 0 < ε → ∃ η K M N ρ D : ℝ, 0 < η ∧ η < ε ∧ η < 1/8 ∧
        0 < K ∧ 0 ≤ M ∧ 0 ≤ N ∧ 0 < ρ ∧ 0 ≤ D ∧
        ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧ |position R (truncated a R)| ≤ ρ / (2 * R) ∧
          ∃ (w v : ℝ → ℝ) (C : ℝ), Modes R M N a.w η w v ∧ |C| ≤ 3+D ∧
            ∃ P : Response a R η C K (R*ρ) (truncated a R) w v,
              Nonempty (InitialLoop R (P.initialK 0)) ∧
              ∀ g : Forcing, Real.sqrt R * ‖g‖ ≤ ρ/2 →
                (∫ x in (0:ℝ)..R, P.initialK g x) = (∫ x in (0:ℝ)..R, truncated a R x) ∧
                Nonempty (InitialLoop R (P.initialK g)) := by
  obtain ⟨a,ha,hω,hw,he,h₀,h₂,hi⟩ := disk_closed_initial
  refine ⟨a,ha,hω,hw,he,h₀,h₂,fun ε hε => ?_⟩
  obtain ⟨η,K,M,N,ρ,D,hp,hu,hη,hK,hM,hN,hρ,hD,ht⟩ := hi ε hε
  refine ⟨η,K,M,N,ρ,D,hp,hu,hη,hK,hM,hN,hρ,hD,?_⟩
  filter_upwards [ht] with R h
  obtain ⟨hR,hb,w,v,C,m,hC,⟨P⟩⟩ := h
  have hi := (truncated_cont a R).intervalIntegrable 0 R (μ := volume)
  have hzero : smallForce R (R*ρ) 0 := (uniform_force hR ρ 0).mpr (by
    rw [norm_zero,mul_zero]
    positivity)
  exact ⟨hR,hb,w,v,C,m,hC,P,(P.realize hR hi _ hzero).2,
    fun g hg => P.realize hR hi g ((uniform_force hR ρ g).mpr hg)⟩


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.initial_family
