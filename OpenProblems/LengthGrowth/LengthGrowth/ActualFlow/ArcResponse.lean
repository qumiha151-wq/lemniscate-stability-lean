import LengthGrowth.ActualFlow.ArcExact
import LengthGrowth.ActualFlow.ArcBase

/-! A Lipschitz response in the forcing variable. All estimates are
uniform in the initial length. The exact position equation uses the
same initial trace as the response. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

open Matching Quarter Corrector

def smallForce (R ρ : ℝ) (g : Forcing) := Real.sqrt R * ‖g‖ ≤ ρ / (2*R)

structure Response (a : Profile) (R η C K ρ : ℝ) (k w v : ℝ → ℝ) where
  Y : Forcing → Fields
  U : Forcing → ℝ → Fin 3 → H
  z : Forcing → Targets
  regular : ∀ g, Regular R a.w η (Y g) ∧ Continuous (U g) ∧
    (∀ᵐ t ∂half, ∀ i : Fin 3, U g t i = (Y g).1 (Fin.castLE (by decide : 3 ≤ 5) i) t)
  equation : ∀ g, Controlled a R η C w v g (Y g) (z g)
  closes : ∀ g, smallForce R ρ g →
    let f := startFn R a.w C w v (U g 0) (z g)
    IntervalIntegrable f volume 0 R ∧
    (∫ x in (0:ℝ)..R, (k+f) x) = (∫ x in (0:ℝ)..R, k x) ∧ position R (k+f) = 0
  bound : ∀ g, smallForce R ρ g → ∀ t, ‖Y g‖ + ‖U g t‖ + ‖z g‖ / Real.sqrt R ≤
    2*K * (‖g‖ + |position R k| / Real.sqrt R)
  lip : ∀ g j, smallForce R ρ g → smallForce R ρ j → ∀ t,
    ‖Y g - Y j‖ + ‖U g t - U j t‖ + ‖z g - z j‖ / Real.sqrt R ≤ 2*K * ‖g-j‖

theorem response_bound {R K : ℝ} (hR : 1 ≤ R) (hK : 0 < K)
    {I : Input} {X r : ℝ}
    (hb : X ≤ K * (‖I.1‖ + ‖I.2‖ / Real.sqrt R))
    (hs : magnitude R I ≤ 2 * (Real.sqrt R * r)) :
    X ≤ 2*K*r := by
  have hp : 0 < Real.sqrt R := Real.sqrt_pos.mpr (by linarith)
  refine hb.trans ?_
  rw [show 2*K*r = K*(2*r) by ring]
  apply mul_le_mul_of_nonneg_left _ hK.le
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add,mul_div_cancel₀ _ hp.ne',mul_left_comm (Real.sqrt R) 2]
  exact hs

theorem ExactData.response {a : Profile} {η R C K ρ : ℝ} {k w v : ℝ → ℝ}
    (h : ExactData a η R C K ρ k w v) (hR : 1 ≤ R) (hK : 0 < K)
    (hk : |position R k| ≤ ρ / (2 * R)) :
    Nonempty (Response a R η C K ρ k w v) := by
  obtain ⟨S,U,s,hs,hl,he⟩ := h
  let I := closingInput R k
  let J := fun g => adjust (I g) (s (I g))
  have ha (g : Forcing) (hg : smallForce R ρ g) : Admissible R ρ (I g) :=
    closing_small hk hg
  have hp : 0 < Real.sqrt R := Real.sqrt_pos.mpr (by linarith)
  have main (i : Input) := (hs i.1 i.2).1
  refine ⟨⟨fun g => (S (J g)).1,fun g t => U t (J g),fun g => (S (J g)).2,
    fun g => ⟨(main (J g)).1,(main (J g)).2.1,(main (J g)).2.2.1⟩,
    fun g => (main (J g)).2.2.2.1,fun g hg => ?_,fun g hg t => ?_,fun g j hg hj t => ?_⟩⟩
  · obtain ⟨_,_,_,hf,h₁,h₂⟩ := he (I g) (ha g hg)
    refine ⟨hf,h₁.trans (add_zero _),h₂.trans (add_neg_cancel _)⟩
  · refine response_bound (I := J g) hR hK ((hs _ _).2 t) ?_
    refine (he (I g) (ha g hg)).2.1.trans_eq ?_
    rw [show I g = closingInput R k g from rfl,closing_size,mul_add (Real.sqrt R),
      mul_div_cancel₀ _ hp.ne']
  · have hd : magnitude R (I g - I j) = Real.sqrt R * ‖g-j‖ := by
      simp [magnitude,I,closingInput]
    have hm : magnitude R (J g - J j) ≤ 2 * (Real.sqrt R * ‖g-j‖) := by
      refine (magnitude_sub _ _ _ _ _).trans ?_
      rw [← hd,two_mul]
      exact add_le_add le_rfl (hl _ _ (ha g hg) (ha j hj))
    have hh := (hs (J g - J j).1 (J g - J j).2).2 t
    have hb := response_bound (I := J g - J j) hR hK hh hm
    simp only [Prod.mk.eta] at hb
    simpa only [map_sub,Prod.fst_sub,Prod.snd_sub] using hb


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.ExactData.response
