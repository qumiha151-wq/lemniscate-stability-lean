import LengthGrowth.ActualFlow.TailSpectral

noncomputable section
namespace LengthGrowth.RotatingFront.Tail

/-- Initial frequency in integer units of 2^(-128). -/
def seedW : ℝ := 39144488583636033607224698318675318085 / 2^128

theorem seedW_bounds : 11/100 ≤ seedW ∧ seedW ≤ 12/100 := by
  norm_num [seedW]

def b00 : ℝ := -61802219414321835571815316399528943550 / 2^128
def b01 : ℝ := 197068258173299813489182955229772790634 / 2^128
def b10 : ℝ := -298955260070399840791980608190622868231 / 2^128
def b11 : ℝ := -175930667299726133333942490999837948752 / 2^128

/-- First four columns of the checked terminal matrix, acting on the
translated tail state (k-1,p,F-1/2,G+ω). -/
def checkedBoundary : V4 →L[ℝ] V2 :=
  pair (b00 • at4 0 + b01 • at4 1 + at4 2)
       (b10 • at4 0 + b11 • at4 1 + at4 3)

def loA : ℝ := 98534129086649906744591477614886395317 / 2^128
def hiA : ℝ := 98534129086649906744591477614886395318 / 2^128
def loV : ℝ := 5/4+2*loA^2-seedW/(4*loA)
def hiV : ℝ := 5/4+2*hiA^2-seedW/(4*hiA)

private def eqn (t : ℝ) := 16*t^2*((5/4+2*t^2)^2-2)

private theorem eqn_le {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : 0 ≤ (5/4+2*t^2)^2-2) : eqn s ≤ eqn t := by
  unfold eqn
  apply le_trans (mul_le_mul_of_nonneg_left (show (5/4+2*s^2)^2-2 ≤ (5/4+2*t^2)^2-2 by
    gcongr) (by positivity : 0 ≤ 16*s^2))
  exact mul_le_mul_of_nonneg_right (by gcongr) ht

theorem isolate (a : ℝ) (ha : 28/100 ≤ a)
    (hr : 16*a^2*((5/4+2*a^2)^2-2) = seedW^2) : loA ≤ a ∧ a ≤ hiA := by
  change eqn a = seedW^2 at hr
  have h : 0 ≤ a := by linarith
  constructor
  · by_contra! he
    have hu := eqn_le h he.le (by norm_num [loA])
    exact (not_lt_of_ge hu) (by rw [hr]; norm_num [eqn,seedW,loA])
  · by_contra! he
    have hq : 0 ≤ (5/4+2*a^2)^2-2 := by
      have hp : 0 ≤ hiA := by norm_num [hiA]
      apply le_trans (by norm_num [hiA] : 0 ≤ (5/4+2*hiA^2)^2-2)
      gcongr
    have hu := eqn_le (by norm_num [hiA]) he.le hq
    exact (not_lt_of_ge hu) (by rw [hr]; norm_num [eqn,seedW,hiA])

private theorem v_le {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    5/4+2*s^2-seedW/(4*s) ≤ 5/4+2*t^2-seedW/(4*t) := by
  have hw : 0 ≤ seedW := by norm_num [seedW]
  gcongr

private def tol : ℝ := 1/(2*10^30)
private theorem trap {x l r : ℝ} (h₁ : l ≤ x) (h₂ : x ≤ r)
    (hl : -tol ≤ l) (hr : r ≤ tol) : |x| ≤ tol :=
  abs_le.mpr ⟨hl.trans h₁,h₂.trans hr⟩

private theorem entries {a v : ℝ} (hl : loA ≤ a) (hr : a ≤ hiA)
    (hv : v = 5/4+2*a^2-seedW/(4*a)) :
    |b00+(3/2-v)| ≤ tol ∧ |b01-2*a| ≤ tol ∧
    |b10+(seedW+2*a*v)| ≤ tol ∧ |b11+(3/2-v+4*a^2)| ≤ tol := by
  have ha : 0 < loA := by norm_num [loA]
  have hp : 0 < a := ha.trans_le hl
  have hu : 0 < hiA := hp.trans_le hr
  have h₁ : loV ≤ v := hv.symm ▸ v_le ha hl
  have h₂ : v ≤ hiV := hv.symm ▸ v_le hp hr
  have h₃ : 0 ≤ loV := by norm_num [loV,loA,seedW]
  have h₄ : 0 ≤ v := h₃.trans h₁
  refine ⟨?_,?_,?_,?_⟩
  · apply trap (l := b00+(3/2-hiV)) (r := b00+(3/2-loV))
    · gcongr
    · gcongr
    · norm_num [tol,b00,hiV,hiA,seedW]
    · norm_num [tol,b00,loV,loA,seedW]
  · apply trap (l := b01-2*hiA) (r := b01-2*loA)
    · gcongr
    · gcongr
    · norm_num [tol,b01,hiA]
    · norm_num [tol,b01,loA]
  · apply trap (l := b10+(seedW+2*loA*loV)) (r := b10+(seedW+2*hiA*hiV))
    · gcongr
    · gcongr
    · norm_num [tol,b10,loV,loA,seedW]
    · norm_num [tol,b10,hiV,hiA,seedW]
  · apply trap (l := b11+(3/2-hiV+4*loA^2)) (r := b11+(3/2-loV+4*hiA^2))
    · gcongr
    · gcongr
    · norm_num [tol,b11,hiV,hiA,loA,seedW]
    · norm_num [tol,b11,loV,loA,hiA,seedW]

theorem checked_close (a v : ℝ) (ha : 28/100 ≤ a) (_ha' : a ≤ 31/100)
    (hr : 16*a^2*((5/4+2*a^2)^2-2) = seedW^2)
    (hv : v = 5/4+2*a^2-seedW/(4*a)) :
    ‖checkedBoundary - boundary seedW a v‖ ≤ 1/10^30 := by
  obtain ⟨hl,hu⟩ := isolate a ha hr
  obtain ⟨h₁,h₂,h₃,h₄⟩ := entries hl hu hv
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  have htol : (1:ℝ)/10^30 = tol + tol := by norm_num [tol]
  rw [htol]
  apply le2
  · convert row_bound h₁ h₂ (coord4 x 0) (coord4 x 1) using 2
    simp [checkedBoundary,boundary]
    ring
  · convert row_bound h₃ h₄ (coord4 x 0) (coord4 x 1) using 2
    simp [checkedBoundary,boundary]
    ring

end LengthGrowth.RotatingFront.Tail
#print axioms LengthGrowth.RotatingFront.Tail.checked_close
