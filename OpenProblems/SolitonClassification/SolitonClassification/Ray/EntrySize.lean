import SolitonClassification.Ray.SignedMiddle

/-! # Transfer smallness on the fixed interval to the scaled coordinates -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

theorem Near.jet_start {L m : ℝ} {x : Shot} (n : Near x (L^3) m) (l : 1000 ≤ L) :
    (x.jet L).W ≤ 10*m^2 := by
  have p : 1 ≤ L := by linarith
  have u : 0 < L := zero_lt_one.trans_le p
  have i : L^3 ∈ Icc 0 (L^3) := right_mem_Icc.mpr (by positivity)
  have div (y z : ℝ) (k : |y| ≤ m) (v : 1 ≤ z) : (y/z)^2 ≤ m^2 := by
    have a : 0 < z := zero_lt_one.trans_le v
    have b := div_le_self (abs_nonneg y) v
    have c := pow_le_pow_left₀ (div_nonneg (abs_nonneg y) a.le) (b.trans k) 2
    rwa [div_pow,sq_abs,← div_pow] at c
  have a : (x.jet L).a^2 ≤ m^2 := div _ _ (n.k _ i) p
  have b : (x.jet L).b^2 ≤ m^2 := div _ _ (n.v _ i) (one_le_pow₀ p)
  have c : (x.jet L).c^2 ≤ m^2 := div _ _ (n.F _ i) (one_le_pow₀ p)
  have d : (x.jet L).d^2 ≤ m^2 := by
    have f := div _ _ (n.G _ i) (one_le_pow₀ (n := 3) p)
    rwa [sub_div,div_self (by positivity : L^3 ≠ 0)] at f
  rw [Jet.W,Jet.split]
  linarith only [a,b,c,d]

structure Bench (L a m q : ℝ) : Prop where
  base : 1000 ≤ L
  pos : 0 < q
  tiny : q ≤ 1/10^12
  scale : 10*q*L^4 ≤ 1
  launch : Launch (L^3) a m
  size : 10*m^2 ≤ q^2/10^6
  angle : m*L^3 ≤ q

theorem prepare {L q : ℝ} (l : 1000 ≤ L) (p : 0 < q)
    (t : q ≤ 1/10^12) (s : 10*q*L^4 ≤ 1) : ∃ a m, Bench L a m q := by
  have r : 1 ≤ L := by linarith
  have y := zero_lt_one.trans_le r
  obtain ⟨a,m,k,w⟩ := launches (S := L^3) (one_le_pow₀ r)
    (by positivity : 0 < min (q/10000) (q/L^3))
  rw [lt_min_iff] at w
  refine ⟨a,m,⟨l,p,t,s,k,?_,((lt_div_iff₀ (by positivity)).mp w.2).le⟩⟩
  linarith only [pow_le_pow_left₀ k.bound.le w.1.le 2,sq_nonneg q]

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Near.jet_start
#print axioms ClosedSimilarity.Limits.Ray.prepare
