import Migration.NormalJacobiTwoDerivatives

noncomputable section
namespace MigrationGeometry.JacobiTransport

/-- Each row stores a rational launch width, a spectral fourth root, an integrated
source bound and the numerator of an upper enclosure after this launch interval. -/
structure Row where
  hNum : ℕ
  hDen : ℕ
  rootNum : ℕ
  rootDen : ℕ
  loadNum : ℕ
  loadDen : ℕ
  upper : ℕ
  deriving Repr, DecidableEq

def scale : ℕ := 10^40
def Row.doseNum (r : Row) := 1005*r.hNum*r.rootNum^4
def Row.doseDen (r : Row) := 1000*r.hDen*r.rootDen^4
def Row.dose (r : Row) : ℝ := r.doseNum/r.doseDen
def Row.load (r : Row) : ℝ := r.loadNum/r.loadDen
def cap (n : ℕ) : ℝ := (n:ℝ)/scale

def Row.check (r : Row) (previous : ℕ) : Bool := decide
  (0<r.doseDen ∧ 0<r.loadDen ∧ 25*r.doseNum < 6*r.doseDen ∧
    (previous*r.loadDen+scale*r.loadNum)*(64*r.doseDen)^64 ≤
    r.upper*r.loadDen*(64*r.doseDen-r.doseNum)^64)

def checkTrace : List Row → ℕ → Bool
  | [], _ => true
  | r::rs, p => r.check p && checkTrace rs r.upper

def finalUpper : List Row → ℕ → ℕ
  | [], p => p
  | r::rs, _ => finalUpper rs r.upper

theorem row_dose_eq (r : Row) :
    r.dose=(1005/1000:ℝ)*((r.hNum:ℝ)/r.hDen)*((r.rootNum:ℝ)/r.rootDen)^4 := by
  unfold Row.dose Row.doseNum Row.doseDen
  push_cast
  simp [div_eq_mul_inv,mul_pow]
  ring

private theorem rational_gain {N D : ℝ} (nh : 0≤N) (dh : 0<D) (small : N<64*D) :
    Real.exp (N/D) ≤ (64*D/(64*D-N))^64 := by
  let x:=N/(64*D)
  have xp : 0≤x := by positivity
  have xl : x<1 := by apply (div_lt_one (by positivity)).mpr small
  have base := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at base
  have m : (1-x)*Real.exp x ≤1 := by
    apply (le_div_iff₀ (Real.exp_pos x)).mp
    rw [one_div]
    linarith only [base]
  have single : Real.exp x≤64*D/(64*D-N) := by
    apply (le_div_iff₀ (by linarith)).mpr
    have pos : 0<64*D := by positivity
    have v:=mul_le_mul_of_nonneg_right m pos.le
    have id : (1-x)*Real.exp x*(64*D) = Real.exp x*(64*D-N) := by
      dsimp [x]
      field_simp
    simpa only [id,one_mul] using v
  calc Real.exp (N/D) = (Real.exp x)^64 := by
         rw [←Real.exp_nat_mul]
         congr 1
         dsimp [x]
         ring
       _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos x).le single _

theorem row_sound {r : Row} {p : ℕ} (hc : r.check p = true) :
    (cap p+r.load)*Real.exp r.dose ≤ cap r.upper := by
  obtain ⟨den,ld,sm,integers⟩:=of_decide_eq_true hc
  have pos : 0<(r.doseDen:ℝ) := by exact_mod_cast den
  have lp : 0<(r.loadDen:ℝ) := by exact_mod_cast ld
  have small : (25:ℝ)*r.doseNum<6*r.doseDen := by exact_mod_cast sm
  have nle : r.doseNum≤64*r.doseDen := by omega
  have gap : 0<(64:ℝ)*r.doseDen-r.doseNum := by linarith
  have sc : 0<(scale:ℝ) := by norm_num [scale]
  have bound : ((p:ℝ)*r.loadDen+(scale:ℝ)*r.loadNum)*(64*r.doseDen:ℝ)^64 ≤
     (r.upper:ℝ)*r.loadDen*(64*r.doseDen-r.doseNum:ℝ)^64 := by
    exact_mod_cast (show (((p*r.loadDen+scale*r.loadNum)*(64*r.doseDen)^64:ℕ):ℝ)≤
      (((r.upper*r.loadDen*(64*r.doseDen-r.doseNum)^64):ℕ):ℝ) by exact_mod_cast integers)
  have gain:=rational_gain (Nat.cast_nonneg r.doseNum) pos (by linarith : (r.doseNum:ℝ)<64*r.doseDen)
  have input : 0≤cap p+r.load := by unfold cap Row.load; positivity
  apply (mul_le_mul_of_nonneg_left gain input).trans
  unfold cap Row.load
  rw [div_pow]
  field_simp [ne_of_gt sc,ne_of_gt lp,ne_of_gt gap]
  linarith only [bound]

/-- Transfer every real recurrence dominated by the actual exponential, allowing
the source estimate on each row to be charged at the start of that interval. -/
theorem trace_sound (rows : List Row) (p : ℕ) (checked : checkTrace rows p=true)
    (x : ℕ→ℝ) (initial : x 0≤cap p)
    (step : ∀i (hi : i<rows.length),
      x (i+1)≤(x i+rows[i].load)*Real.exp rows[i].dose) :
    x rows.length ≤ cap (finalUpper rows p) := by
  induction rows generalizing p x with
  | nil => exact initial
  | cons r rs ih =>
    obtain ⟨rc,tail⟩:=Bool.and_eq_true_iff.mp checked
    have one:=step 0 (by simp)
    simp only [List.getElem_cons_zero,Nat.zero_add] at one
    apply ih r.upper tail (fun i=>x (i+1))
    · exact one.trans ((mul_le_mul_of_nonneg_right (add_le_add_left initial _) (Real.exp_pos _).le).trans
        (row_sound rc))
    · intro i hi
      exact step (i+1) (by simpa using hi)

end MigrationGeometry.JacobiTransport
#print axioms MigrationGeometry.JacobiTransport.trace_sound
