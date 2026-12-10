import LengthGrowth.ActualFlow.RadialWienerSeries
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace LengthGrowth.RadialWiener

def groupedCoefficient {α β : Type*} (index : α → β) (c : α → ℂ) (n : β) :=
  ∑' x : {x // index x=n},c x.val

theorem grouped_weighted_bound {α β : Type*} (index : α → β) (w : β → ℝ) (w1 : ∀ n, 1 ≤ w n)
    (c : α → ℂ) (s : Summable (fun x => w (index x)*‖c x‖)) :
    Summable (fun n => w n*‖groupedCoefficient index c n‖) ∧
      (∑'n,w n*‖groupedCoefficient index c n‖) ≤ ∑'x,w (index x)*‖c x‖ := by
  let f := fun x => w (index x)*‖c x‖
  let e := Equiv.sigmaFiberEquiv index
  let row := fun n => ∑' x : {x // index x=n},f x.val
  have wp n : 0 ≤ w n := zero_le_one.trans (w1 n)
  have cs : Summable (fun x => ‖c x‖) := Summable.of_nonneg_of_le (fun x => norm_nonneg _)
    (fun x => le_mul_of_one_le_left (norm_nonneg _) (w1 _)) s
  have rs (n : β) : Summable (fun x : {x // index x=n} => f x.val) := s.subtype _
  have normRow : HasSum row (∑'x,f x) := (e.hasSum_iff.mpr s.hasSum).sigma (fun n => (rs n).hasSum)
  have bound (n : β) : w n*‖groupedCoefficient index c n‖ ≤ row n := by
    have h := norm_tsum_le_tsum_norm (cs.subtype (fun x => index x=n))
    refine (mul_le_mul_of_nonneg_left h (wp n)).trans_eq ?_
    rw [←tsum_mul_left]
    apply tsum_congr
    intro x
    dsimp [f]
    rw [x.property]
  have nb := Summable.of_nonneg_of_le (fun n => mul_nonneg (wp n) (norm_nonneg _)) bound normRow.summable
  exact ⟨nb,(nb.tsum_le_tsum bound normRow.summable).trans_eq normRow.tsum_eq⟩

def coverFreq (m : ℝ) (n : ℤ) := (n:ℝ)/m
def tupleCoefficient {k : ℕ} (m : ℝ) (a : ℤ → ℂ) (j : Fin k → ℕ) (f : Fin k → ℤ) :=
  ∏i,((coverFreq m (f i) : ℂ)*Complex.I)^(j i)*a (f i)

/-- The actual complex output coefficient, obtained by adding every tuple
with its specified integer output frequency, satisfies the tame bound. -/
theorem angular_product_spectrum {k : ℕ} (m : ℝ) (a : ℤ → ℂ) (j : Fin (k+1) → ℕ)
    (ord : ∑i,(j i-1) ≤ 3)
    (low : Summable (fun n => weight (coverFreq m n)*‖a n‖))
    (high : Summable (fun n => weight (coverFreq m n)^5*‖a n‖)) :
    let c := groupedCoefficient (fun f : Fin (k+1) → ℤ => ∑i,f i) (tupleCoefficient m a j)
    Summable (fun n => weight (coverFreq m n)*‖c n‖) ∧
    (∑'n,weight (coverFreq m n)*‖c n‖) ≤ ((k+1:ℕ):ℝ)^2 *
        (∑'n,weight (coverFreq m n)^5*‖a n‖)*(∑'n,weight (coverFreq m n)*‖a n‖)^k := by
  let idx := fun f : Fin (k+1) → ℤ => ∑i,f i
  have eq (f : Fin (k+1) → ℤ) :
      weight (∑i,coverFreq m (f i)) * (∏i,|coverFreq m (f i)|^(j i)*‖a (f i)‖) =
        weight (coverFreq m (idx f))*‖tupleCoefficient m a j f‖ := by
    simp only [idx,coverFreq,tupleCoefficient,Int.cast_sum,Finset.sum_div,norm_prod,norm_mul,norm_pow,
      Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,mul_one]
  obtain ⟨s,budget⟩ := series_convolution (coverFreq m) (fun n => ‖a n‖) (fun n => norm_nonneg _) low high j ord
  simp_rw [eq] at s budget
  have result := grouped_weighted_bound idx (fun n => weight (coverFreq m n))
    (fun n => by unfold weight; linarith [abs_nonneg (coverFreq m n)]) (tupleCoefficient m a j) s
  exact ⟨result.1,result.2.trans budget⟩

end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.angular_product_spectrum
