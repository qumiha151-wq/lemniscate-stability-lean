import LengthGrowth.ActualFlow.ShortPolynomialRows
import LengthGrowth.ActualFlow.ShortSigns

noncomputable section
open Set
namespace LengthGrowth.RotatingFront.Short.Signed
open Tail Matching

/-- Common denominator 4q² for the early growth rate. -/
def earlyNum (q m k f g : ℤ) : ℤ :=
  let d := max (2*q^2-3*m^2) (3*k^2-2*q^2)
  max (max (d+2*q*(f+g)) (2*q^2+d)) (2*q^2+2*q*g)

/-- Common denominator 10⁸q² for the late growth rate. The input u
is the bound on the shifted curvature numerator. -/
def lateNum (q k u f g : ℤ) : ℤ :=
  29*10^6*q^2 + 3*10^8*max (max (3*(k+q)*u) (2*q*(u+g))) (2*q*(u+f))

def signCheck (i : ℕ) (y : Fin 5 → Polynomial ℤ) : Prop :=
  if i = 0 then hi 56 (y 1) < -2*grid
  else if i < 10 then 10*hi 56 (y 0) < -grid
  else if i = 10 then grid < lo 56 (y 1)
  else grid < 10*lo 56 (y 0)

def rateCheck (i : ℕ) (y : Fin 5 → Polynomial ℤ) : Prop :=
  let k := magp 56 (y 0) 0
  let M : ℤ := (Budget.row i).m
  if i < 30 then
    10^8 * earlyNum grid (floorp 56 (y 0)) k
      (magp 56 (y 2) 0) (magp 56 (y 3) 0) ≤ 4*grid^2*M
  else
    lateNum grid k (magp 56 (y 0) grid)
      (magp 56 (y 2) (grid/2)) (magp 56 (y 3) (-omegaInt)) ≤ grid^2*M

def checks (i : ℕ) (y : Fin 5 → Polynomial ℤ) : Prop :=
  signCheck i y ∧ 5*magp 56 (y 0) 0 ≤ 12*grid ∧ rateCheck i y

instance (i : ℕ) (y : Fin 5 → Polynomial ℤ) : Decidable (checks i y) := by
  unfold checks signCheck rateCheck
  dsimp only
  infer_instance

theorem early_num_le {q m k f g : ℤ} {M : ℕ} (hq : 0 < (q:ℝ))
    (h : 10^8*earlyNum q m k f g ≤ 4*q^2*(M:ℤ)) :
    earlyRate ((m:ℝ)/q) ((k:ℝ)/q) ((f:ℝ)/q) ((g:ℝ)/q) ≤ (M:ℝ)/10^8 := by
  let d := max (2*(q:ℝ)^2-3*(m:ℝ)^2) (3*(k:ℝ)^2-2*(q:ℝ)^2)
  have hd : max (1-3/2*((m:ℝ)/q)^2) (3/2*((k:ℝ)/q)^2-1) =
      d/(2*(q:ℝ)^2) := by
    unfold d
    rw [←max_div_div_right (by positivity : 0 ≤ 2*(q:ℝ)^2)]
    congr 1 <;> field_simp
  have hr : (10:ℝ)^8 * max (max (d+2*q*((f:ℝ)+g)) (2*(q:ℝ)^2+d))
      (2*(q:ℝ)^2+2*q*g) ≤ 4*(q:ℝ)^2*M := by
    unfold d
    unfold earlyNum at h
    exact_mod_cast h
  have a := (mul_le_mul_of_nonneg_left
    (show d+2*q*((f:ℝ)+g) ≤ _ from
      (le_max_left _ _).trans (le_max_left _ _)) (by norm_num : (0:ℝ) ≤ 10^8)).trans hr
  have b := (mul_le_mul_of_nonneg_left
    (show 2*(q:ℝ)^2+d ≤ _ from
      (le_max_right _ _).trans (le_max_left _ _)) (by norm_num : (0:ℝ) ≤ 10^8)).trans hr
  have c := (mul_le_mul_of_nonneg_left (le_max_right _ _)
    (by norm_num : (0:ℝ) ≤ 10^8)).trans hr
  unfold earlyRate
  dsimp only
  rw [hd, div_le_iff₀ (by norm_num : (0:ℝ) < 2), max_le_iff, max_le_iff]
  refine ⟨⟨?_,?_⟩,?_⟩
  · field_simp
    linarith only [a]
  · field_simp
    linarith only [b]
  · have u := (le_of_mul_le_mul_left (show
        (q:ℝ) * (10^8*(2*q+2*g)) ≤ (q:ℝ) * (4*q*M) by
          linarith only [c]) hq)
    field_simp
    linarith only [u]

theorem late_num_le {q k u f g : ℤ} {M : ℕ} (hq : 0 < (q:ℝ))
    (h : lateNum q k u f g ≤ q^2*(M:ℤ)) :
    lateRate ((k:ℝ)/q) ((u:ℝ)/q) ((f:ℝ)/q) ((g:ℝ)/q) ≤ (M:ℝ)/10^8 := by
  let d := max (max (3*((k:ℝ)+q)*u) (2*q*((u:ℝ)+g))) (2*q*((u:ℝ)+f))
  have hd : max (max (3/2*((k:ℝ)/q+1)*((u:ℝ)/q)) ((u:ℝ)/q+(g:ℝ)/q))
      ((u:ℝ)/q+(f:ℝ)/q) = d/(2*(q:ℝ)^2) := by
    unfold d
    rw [←max_div_div_right (by positivity : 0 ≤ 2*(q:ℝ)^2),
      ←max_div_div_right (by positivity : 0 ≤ 2*(q:ℝ)^2)]
    congr 1
    · congr 1 <;> field_simp
    · field_simp
  have hr : (29:ℝ)*10^6*(q:ℝ)^2 + 3*10^8*d ≤ (q:ℝ)^2*M := by
    unfold d
    unfold lateNum at h
    exact_mod_cast h
  unfold lateRate
  rw [hd]
  field_simp
  linarith only [hr]

private theorem sign_of_check {i : ℕ} {y : Fin 5 → Polynomial ℤ} (h : signCheck i y)
    (hd : ∀ j, (y j).natDegree ≤ 56) {x : ℝ} (hx : x ∈ Icc 0 1) :
    SignTest i (fun j => scale (y j) x) := by
  have q := grid_pos
  have a := interval (hd 0) hx
  have b := interval (hd 1) hx
  unfold signCheck at h
  unfold SignTest scale
  split_ifs at h ⊢
  · have e : (hi 56 (y 1):ℝ) < -2*(grid:ℝ) := by exact_mod_cast h
    exact (div_lt_iff₀ q).mpr (b.2.trans_lt e)
  · have e : 10*(hi 56 (y 0):ℝ) < -(grid:ℝ) := by exact_mod_cast h
    apply (div_lt_iff₀ q).mpr
    linarith only [a.2,e]
  · have e : (grid:ℝ) < (lo 56 (y 1):ℝ) := by exact_mod_cast h
    rw [lt_div_iff₀ q,one_mul]
    exact e.trans_le b.1
  · have e : (grid:ℝ) < 10*(lo 56 (y 0):ℝ) := by exact_mod_cast h
    apply (lt_div_iff₀ q).mpr
    linarith only [a.1,e]

private theorem rows_of_check {i : ℕ} {y : Fin 5 → Polynomial ℤ} (h : rateCheck i y)
    (hd : ∀ j, (y j).natDegree ≤ 56) {x : ℝ} (hx : x ∈ Icc 0 1) :
    Rows i (fun j => scale (y j) x) := by
  unfold rateCheck at h
  dsimp only at h
  unfold Rows
  split_ifs at h ⊢
  · refine early_rows_of_bounds (Km := (floorp 56 (y 0):ℝ)/(grid:ℝ))
      (K := cap 56 (y 0) 0) (F := cap 56 (y 2) 0) (G := cap 56 (y 3) 0) ?_ ?_ ?_ ?_ ?_ (early_num_le (M := (Budget.row i).m) grid_pos h)
    · exact div_nonneg (by exact_mod_cast floorp_nonneg 56 (y 0)) grid_pos.le
    · exact lower (hd 0) hx grid_pos
    · exact unshifted (hd 0) hx grid_pos
    · exact unshifted (hd 2) hx grid_pos
    · exact unshifted (hd 3) hx grid_pos
  · refine late_rows_of_bounds (K := cap 56 (y 0) 0) (U := cap 56 (y 0) grid)
      (F := cap 56 (y 2) (grid/2)) (G := cap 56 (y 3) (-omegaInt)) ?_ ?_ ?_ ?_ (late_num_le (M := (Budget.row i).m) grid_pos h)
    · exact unshifted (hd 0) hx grid_pos
    · have h := upper (hd 0) hx grid_pos grid
      rw [div_self grid_pos.ne'] at h
      exact h
    · have h := upper (hd 2) hx grid_pos (grid/2)
      rw [show ((grid/2 : ℤ):ℝ)/(grid:ℝ) = 1/2 by norm_num [grid]] at h
      exact h
    · have h := upper (hd 3) hx grid_pos (-omegaInt)
      rw [show ((-omegaInt:ℤ):ℝ)/(grid:ℝ) = -seedW by norm_num [omegaInt,grid,seedW],
        sub_neg_eq_add] at h
      exact h

/-- Every point of a segment inherits its sign test, curvature box
and the selected row estimates from integer inequalities. -/
theorem checked {i : ℕ} {y : Fin 5 → Polynomial ℤ} (h : checks i y)
    (hd : ∀ j, (y j).natDegree ≤ 56) {x : ℝ} (hx : x ∈ Icc 0 1) :
    SignTest i (fun j => scale (y j) x) ∧ |scale (y 0) x| ≤ 12/5 ∧
      Rows i (fun j => scale (y j) x) := by
  refine ⟨sign_of_check h.1 hd hx,?_,rows_of_check h.2.2 hd hx⟩
  apply (unshifted (hd 0) hx grid_pos).trans
  have u : 5*(magp 56 (y 0) 0 : ℝ) ≤ 12*(grid:ℝ) := by exact_mod_cast h.2.1
  rw [div_le_iff₀ grid_pos]
  linarith only [u]

end LengthGrowth.RotatingFront.Short.Signed
#print axioms LengthGrowth.RotatingFront.Short.Signed.checked
