import Migration.EnergyClosure
import Migration.EnergyPack
import Migration.QuarterWordEnergies

/-! Integral, self-conjugate inputs from the raw Fourier encoding. -/

noncomputable section
open scoped ComplexConjugate
namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.RestartDuhamel Laurent EnergyDigit KernelMoments
set_option maxHeartbeats 1200000

abbrev Code := ℤ × ℤ
abbrev Mode := Raw → Code

def complex (z : Code) := gauss z.1 z.2
def signed (f : Mode) (a : Raw) := if a.time=0 then complex (f a) else 2*complex (f a)
def series (f : Mode) (l : List Raw) := row (signed f) l

private theorem pair_self (t : ℤ) (n : ℕ) (z : ℂ) : SelfConj (pair t n z) := by
  rintro ⟨j,k⟩
  simp only [pair,mirror,Finsupp.add_apply,Finsupp.single_apply,Prod.mk.injEq,
    map_add,apply_ite (starRingEnd ℂ),map_zero,starRingEnd_self_apply]
  have a : (n:ℤ) = -k ↔ -(n:ℤ) = k := by omega
  have b : -(n:ℤ) = -k ↔ (n:ℤ) = k := by omega
  simp only [a,b]
  exact add_comm _ _

private theorem single_integer (k : Index) {z : ℂ} (h : Integral z) :
    IntegerRows (Finsupp.single k z) := by
  intro a
  rw [Finsupp.single_apply]
  split
  · exact h
  · exact Integral.zero

private theorem pair_integer (t : ℤ) (n : ℕ) (z : Code) :
    IntegerRows (pair t n (complex z)) := by
  exact (single_integer _ (show Integral (complex z) from
    ⟨z.1,z.2,by simp [complex,gauss]⟩)).add (single_integer _
      (show Integral (conj (complex z)) from ⟨z.1,-z.2,by simp [complex,gauss]⟩))

theorem cell_eq (f : Mode) (a : Raw) :
    cell a (signed f a) = if a.time=0 then pair 0 a.space (complex (f a))
      else pair a.time a.space (complex (f a))+pair (-(a.time:ℤ)) a.space (complex (f a)) := by
  by_cases e : a.time=0
  · simp [cell,signed,e]
  · have h : (2:ℂ)*complex (f a)/2=complex (f a) := by ring
    simp [cell,signed,e,h]

theorem series_valid (f : Mode) (l : List Raw) :
    SelfConj (series f l) ∧ IntegerRows (series f l) := by
  induction l with
  | nil =>
    change SelfConj 0 ∧ IntegerRows 0
    exact ⟨by simp [SelfConj],fun _ => Integral.zero⟩
  | cons a l ih =>
    rw [series,row_cons,cell_eq]
    split
    · exact ⟨(pair_self _ _ _).add ih.1,(pair_integer _ _ _).add ih.2⟩
    · exact ⟨((pair_self _ _ _).add (pair_self _ _ _)).add ih.1,
        ((pair_integer _ _ _).add (pair_integer _ _ _)).add ih.2⟩

private theorem scale_pair (c : ℝ) (t : ℤ) (n : ℕ) (z : ℂ) :
    scale c (pair t n z) = pair t n (c*z) := by
  simp only [scale,pair,twist_add,twist_single,map_mul,Complex.conj_ofReal]

private theorem scale_cell (c : ℝ) (a : Raw) (z : ℂ) :
    scale c (cell a z) = cell a (c*z) := by
  by_cases e : a.time=0
  · simp only [cell,if_pos e,scale_pair]
  · have sc (p q : Series) : scale c (p+q)=scale c p+scale c q := twist_add _ _ _
    simp only [cell,if_neg e,sc,scale_pair,mul_div_assoc]

theorem scale_row (c : ℝ) (g : Raw → ℂ) (f : Mode)
    (h : ∀ a, (c:ℂ)*g a = signed f a) (l : List Raw) :
    scale c (row g l) = series f l := by
  induction l with
  | nil => simp [series,row,scale,twist]
  | cons a l ih =>
    have sc (p q : Series) : scale c (p+q)=scale c p+scale c q := twist_add _ _ _
    rw [row_cons,sc,scale_cell,h,ih]
    rfl

theorem scale_product (p q : Series) (a b : ℂ) :
    convolve (scale a p) (scale b q) = scale (a*b) (convolve p q) := by
  apply Finsupp.ext
  intro k
  have sc (c : ℂ) (s : Series) : scale c s k = c*s k := twist_apply _ _ _
  rw [sc,at_product,at_product]
  have sub : (scale a p).support ⊆ p.support := by
    intro c
    contrapose!
    simp only [Finsupp.notMem_support_iff,scale,twist_apply]
    intro e
    simp [e]
  change ((scale a p).sum fun i z => z*scale b q (k-i)) = _
  rw [Finsupp.sum_of_support_subset _ sub _ (by simp),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [scale,twist_apply]
  ring

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput.series_valid
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput.scale_product
