import LengthGrowth.LongChords.ZeroArc

/-! # Stability under bounded variation of spatial tests -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace LengthGrowth.LongChords.Recovery.Material.Zero

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open Oscillation Oscillation.Rotor
variable {H : ℝ → ℝ → ℝ} {B : ℝ}
variable {ρ M₀ : ℕ → ℝ} {w : ∀ n,Axis K (ρ n) (M₀ n)}
variable {X₀ X₁ W₀ W₁ S₀ : ℕ → ℝ → ℝ} {f g l v₀ q u₁ : ℝ → ℝ}

open Average
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {z₀ : ∀ n,Axis K (ρ n) (M₀ n)}

variable {G : ℝ → ℝ} {j : ℕ → ℕ}

theorem ArcLimit.grid (d : ArcLimit f C ε) (s : Continuous g) (p : Major A g q) (n : ℕ) :
    |pair g f|≤(norm₁ g/delta n+A)*√(C*(delta n+ε)) := by
  let z (k : ℕ) := (k:ℝ)*delta n
  have l : z 0=0 := by simp [z]
  have r : z (n+1)=1 := by
    simp only [z,delta,Nat.cast_add,Nat.cast_one];field_simp
  have m (k) : z (k+1)-z k=delta n := by unfold z;push_cast;ring
  have t : delta n≤1 := by unfold delta;rw [div_le_iff₀ (by positivity)];simp
  have b (k) (_ : k∈Finset.range (n+1)) :
      (∫ x in z k..z (k+1),|g x*f x|) ≤
        ((∫ x in z k..z (k+1),|g x|)/delta n+(q (z (k+1))-q (z k)))*√(C*(delta n+ε)) := by
    have j := d.cell (show z k<z (k+1) from sub_pos.mp ((m k).trans_gt (delta_pos n)))
      (by linarith only [t,m k]) s p
    rwa [m k] at j
  have u := Finset.sum_le_sum b
  rw [intervalIntegral.sum_integral_adjacent_intervals (f:=fun x => |g x*f x|) (a:=z)
      (fun _ _ => ((s.mul d.ct).abs.intervalIntegrable _ _)),
    ←Finset.sum_mul,Finset.sum_add_distrib,←Finset.sum_div,
    intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => s.abs.intervalIntegrable _ _),
    Finset.sum_range_sub (fun k => q (z k)),l,r] at u
  have j := p.shift 0
  rw [zero_add] at j
  exact ((intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans u).trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl j) (Real.sqrt_nonneg _))

theorem Major.sub (p : Major A f q) (b : Major B g l) :
    Major (A+B) (fun x => f x-g x) (fun x => q x+l x) := by
  refine ⟨?_,by rw [p.start,b.start,add_zero],?_⟩
  · intro x y k
    rw [sub_sub_sub_comm,add_sub_add_comm]
    exact (abs_sub _ _).trans (add_le_add (p.diff k) (b.diff k))
  intro x
  rw [add_sub_add_comm]
  exact add_le_add (p.shift x) (b.shift x)

end

/-! ## Uniformly bounded variation and vanishing spatial errors -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open Oscillation Oscillation.Rotor
variable {H : ℝ → ℝ → ℝ} {B : ℝ}
variable {ρ M₀ : ℕ → ℝ} {w : ∀ n,Axis K (ρ n) (M₀ n)}
variable {X₀ X₁ W₀ W₁ S₀ : ℕ → ℝ → ℝ} {f g l v₀ q u₁ : ℝ → ℝ}

open Average
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {z₀ : ∀ n,Axis K (ρ n) (M₀ n)}

variable {G : ℝ → ℝ} {j : ℕ → ℕ}

theorem vanish_pair (d : ∀ n,ArcLimit (X₀ n) C (ρ n)) (l : Tendsto ρ atTop (𝓝 0))
    (s : ∀ n,Continuous (X₁ n)) (p : ∀ n,∃ q,Major A (X₁ n) q)
    (h : Tendsto (fun n => norm₁ (X₁ n)) atTop (𝓝 0)) :
    Tendsto (fun n => pair (X₁ n) (X₀ n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε r
  have v : Tendsto (fun n => A*√(C*delta n)) atTop (𝓝 0) := by
    have e : Tendsto delta atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [mul_zero,Real.sqrt_zero] using (e.const_mul C).sqrt.const_mul A
  obtain ⟨k,e⟩ := (v.eventually (gt_mem_nhds r)).exists
  have u := ((h.div_const (delta k)).add_const A).mul (((l.const_add (delta k)).const_mul C).sqrt)
  rw [zero_div,zero_add,add_zero] at u
  filter_upwards [u.eventually (gt_mem_nhds e)] with n i
  obtain ⟨q,z⟩ := p n
  rw [Real.dist_eq,sub_zero]
  exact ((d n).grid (s n) z k).trans_lt i

theorem ArcLimit.total_cap (d : ArcLimit f C ε) (i : ε≤1) :
    norm₁ f≤√(2*|C|) := by
  have k := d.upper 0 1 ⟨zero_le_one,by simp⟩
  rw [sub_zero] at k
  refine Real.le_sqrt_of_sq_le (k.trans ?_)
  have a := d.small
  rw [mul_comm (2:ℝ)]
  exact mul_le_mul (le_abs_self _) (by linarith) (by positivity) (abs_nonneg _)

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.ArcLimit.grid
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Major.sub
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.vanish_pair
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.ArcLimit.total_cap
