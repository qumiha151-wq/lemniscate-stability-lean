import LengthGrowth.ActualFlow.QuadSquare
import LengthGrowth.ActualFlow.ScaleDrift

/-! Uniform bounds for the actual nonlinear remainder. They require
only two spatial derivatives, even though the full equation is fourth order. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching


def curvatureEnergy (L : ℝ) (u : ℝ → ℝ) :=
  ∫ s in (0:ℝ)..L, (deriv (deriv u) s)^2

theorem front_quad {a : Profile} (h : Matching.Front a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L δ ε : ℝ} {u w : ℝ → ℝ},
      0 ≤ L → 0 ≤ δ → 0 ≤ ε → δ ≤ 1 →
      ContDiff ℝ 2 u → ContDiff ℝ 2 w →
      (∀ x ∈ Icc (0:ℝ) L, |u x| ≤ δ ∧ |deriv u x| ≤ δ ∧ |w x| ≤ δ ∧ |deriv w x| ≤ δ) →
      (∀ x ∈ Icc (0:ℝ) L, |u x - w x| ≤ ε ∧ |deriv u x - deriv w x| ≤ ε) →
      (∫ s in (0:ℝ)..L, (bNonlin a.k u s - bNonlin a.k w s)^2) ≤
        C * (L*((1+L)*δ*ε)^2 +
          δ^2*(∫ s in (0:ℝ)..L, (deriv (deriv u) s - deriv (deriv w) s)^2) +
          ε^2*curvatureEnergy L w) := by
  obtain ⟨D,hD,hj⟩ := truncated_jet_compare h
  obtain ⟨C,hC,hc⟩ := quad_square hD
  have hk : ContDiff ℝ 2 a.k := contDiff_infty.mp a.smooth.1 2
  refine ⟨C,hC,?_⟩
  intro L δ ε u w hL hd he h₁ hu hw hb hm
  refine hc hL hd he h₁ hk hu hw ?_ hb hm
  intro x hx
  have hp (n : ℕ) (hn : n ≤ 4) := (hj 1 le_rfl n hn x hx.1).2.1
  refine ⟨hp 0 (by decide),?_,?_⟩
  · simpa only [iteratedDeriv_one] using hp 1 (by decide)
  · simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hp 2 (by decide)

theorem front_quad_zero {a : Profile} (h : Matching.Front a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L δ : ℝ} {u : ℝ → ℝ},
      0 ≤ L → 0 ≤ δ → δ ≤ 1 → ContDiff ℝ 2 u →
      (∀ x ∈ Icc (0:ℝ) L, |u x| ≤ δ ∧ |deriv u x| ≤ δ) →
      (∫ s in (0:ℝ)..L, (bNonlin a.k u s)^2) ≤
        C * δ^2 * (L*((1+L)*δ)^2 + curvatureEnergy L u) := by
  obtain ⟨C,hC,hc⟩ := front_quad h
  refine ⟨C,hC,?_⟩
  intro L δ u hL hd h₁ hu hb
  have hz : ContDiff ℝ 2 (0 : ℝ → ℝ) := contDiff_const
  have hn : bNonlin a.k 0 = 0 := by
    funext s
    simp [bNonlin,localQuadratic,gNonlin]
  have hh := hc hL hd hd h₁ hu hz
    (fun x hx => ⟨(hb x hx).1,(hb x hx).2,by simpa using hd,by simpa using hd⟩)
    (fun x hx => by simpa using hb x hx)
  rw [hn] at hh
  simp only [Pi.zero_apply,sub_zero] at hh
  refine hh.trans_eq ?_
  simp [curvatureEnergy]
  ring

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.front_quad
#print axioms LengthGrowth.RotatingFront.Rows.Join.front_quad_zero
