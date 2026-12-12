import Migration.FourierLaunchFourthRaw

noncomputable section
namespace MigrationGeometry.RestartDuhamel.ExactInitial.FourthChain
set_option linter.unusedVariables false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
private theorem amul {a b c d : ℝ} (u : |a|≤b) (v : |c|≤d) : |a*c|≤b*d :=
  (abs_mul a c).le.trans (mul_le_mul u v (abs_nonneg _) ((abs_nonneg _).trans u))
private theorem aadd {a b c d : ℝ} (u : |a|≤b) (v : |c|≤d) : |a+c|≤b+d :=
  (abs_add_le a c).trans (add_le_add u v)
private theorem apow {a b : ℝ} (u : |a|≤b) (n : ℕ) : |a^n|≤b^n :=
  (abs_pow a n).le.trans (pow_le_pow_left₀ (abs_nonneg _) u n)

def jet1 (A S M U V W Y : ℝ→ℝ) (x : ℝ) : ℝ :=
  (M x)*(U x) + (A x)*(M x)*(U x)

def jet2 (A S M U V W Y : ℝ→ℝ) (x : ℝ) : ℝ :=
  (2:ℝ)*(S x)*(M x)^2*(U x)^2 + (M x)^2*(V x) + (3:ℝ)*(A x)*(S x)*(M x)^2*(U x)^2 + (A x)*(M x)^2*(V x)

def jet3 (A S M U V W Y : ℝ→ℝ) (x : ℝ) : ℝ :=
  (9:ℝ)*(S x)^2*(M x)^3*(U x)^3 + (-2:ℝ)*(A x)*(M x)^3*(U x)^3 + (-5:ℝ)*(A x)^2*(M x)^3*(U x)^3 + (7:ℝ)*(S x)*(M x)^3*(U x)*(V x) + (M x)^3*(W x) + (15:ℝ)*(A x)*(S x)^2*(M x)^3*(U x)^3 + (-3:ℝ)*(A x)^3*(M x)^3*(U x)^3 + (10:ℝ)*(A x)*(S x)*(M x)^3*(U x)*(V x) + (A x)*(M x)^3*(W x)

def jet4 (A S M U V W Y : ℝ→ℝ) (x : ℝ) : ℝ :=
  (60:ℝ)*(S x)^3*(M x)^4*(U x)^4 + (-38:ℝ)*(A x)*(S x)*(M x)^4*(U x)^4 + (-92:ℝ)*(A x)^2*(S x)*(M x)^4*(U x)^4 + (65:ℝ)*(S x)^2*(M x)^4*(U x)^2*(V x) + (-2:ℝ)*(S x)*(M x)^4*(U x)^4 + (-13:ℝ)*(A x)*(M x)^4*(U x)^2*(V x) + (-32:ℝ)*(A x)^2*(M x)^4*(U x)^2*(V x) + (7:ℝ)*(S x)*(M x)^4*(V x)^2 + (11:ℝ)*(S x)*(M x)^4*(U x)*(W x) + (M x)^4*(Y x) + (105:ℝ)*(A x)*(S x)^3*(M x)^4*(U x)^4 + (-57:ℝ)*(A x)^3*(S x)*(M x)^4*(U x)^4 + (105:ℝ)*(A x)*(S x)^2*(M x)^4*(U x)^2*(V x) + (-19:ℝ)*(A x)^3*(M x)^4*(U x)^2*(V x) + (10:ℝ)*(A x)*(S x)*(M x)^4*(V x)^2 + (15:ℝ)*(A x)*(S x)*(M x)^4*(U x)*(W x) + (A x)*(M x)^4*(Y x)

theorem dJet1 (A S M U V W Y : ℝ→ℝ)
    (dA : ∀x, HasDerivAt A ((S x)*(M x)*(U x) + (2:ℝ)*(A x)*(S x)*(M x)*(U x)) x)
    (dM : ∀x, HasDerivAt M ((S x)*(M x)^2*(U x)) x)
    (dU : ∀x, HasDerivAt U ((M x)*(V x)) x)
    (x : ℝ) : HasDerivAt (jet1 A S M U V W Y) (jet2 A S M U V W Y x) x := by
  apply (((dM x).mul (dU x)).add (((dA x).mul (dM x)).mul (dU x))).congr_deriv
  unfold jet2
  dsimp
  ring

theorem dJet2 (A S M U V W Y : ℝ→ℝ)
    (dA : ∀x, HasDerivAt A ((S x)*(M x)*(U x) + (2:ℝ)*(A x)*(S x)*(M x)*(U x)) x)
    (dS : ∀x, HasDerivAt S ((S x)^2*(M x)*(U x) + (-1:ℝ)*(A x)*(M x)*(U x) + (-1:ℝ)*(A x)^2*(M x)*(U x)) x)
    (dM : ∀x, HasDerivAt M ((S x)*(M x)^2*(U x)) x)
    (dU : ∀x, HasDerivAt U ((M x)*(V x)) x)
    (dV : ∀x, HasDerivAt V ((M x)*(W x)) x)
    (x : ℝ) : HasDerivAt (jet2 A S M U V W Y) (jet3 A S M U V W Y x) x := by
  apply (((((((hasDerivAt_const x (2:ℝ)).mul (dS x)).mul ((dM x).pow 2)).mul ((dU x).pow 2)).add (((dM x).pow 2).mul (dV x))).add (((((hasDerivAt_const x (3:ℝ)).mul (dA x)).mul (dS x)).mul ((dM x).pow 2)).mul ((dU x).pow 2))).add (((dA x).mul ((dM x).pow 2)).mul (dV x))).congr_deriv
  unfold jet3
  dsimp
  ring

theorem dJet3 (A S M U V W Y : ℝ→ℝ)
    (dA : ∀x, HasDerivAt A ((S x)*(M x)*(U x) + (2:ℝ)*(A x)*(S x)*(M x)*(U x)) x)
    (dS : ∀x, HasDerivAt S ((S x)^2*(M x)*(U x) + (-1:ℝ)*(A x)*(M x)*(U x) + (-1:ℝ)*(A x)^2*(M x)*(U x)) x)
    (dM : ∀x, HasDerivAt M ((S x)*(M x)^2*(U x)) x)
    (dU : ∀x, HasDerivAt U ((M x)*(V x)) x)
    (dV : ∀x, HasDerivAt V ((M x)*(W x)) x)
    (dW : ∀x, HasDerivAt W ((M x)*(Y x)) x)
    (x : ℝ) : HasDerivAt (jet3 A S M U V W Y) (jet4 A S M U V W Y x) x := by
  apply ((((((((((((hasDerivAt_const x (9:ℝ)).mul ((dS x).pow 2)).mul ((dM x).pow 3)).mul ((dU x).pow 3)).add ((((hasDerivAt_const x (-2:ℝ)).mul (dA x)).mul ((dM x).pow 3)).mul ((dU x).pow 3))).add ((((hasDerivAt_const x (-5:ℝ)).mul ((dA x).pow 2)).mul ((dM x).pow 3)).mul ((dU x).pow 3))).add (((((hasDerivAt_const x (7:ℝ)).mul (dS x)).mul ((dM x).pow 3)).mul (dU x)).mul (dV x))).add (((dM x).pow 3).mul (dW x))).add (((((hasDerivAt_const x (15:ℝ)).mul (dA x)).mul ((dS x).pow 2)).mul ((dM x).pow 3)).mul ((dU x).pow 3))).add ((((hasDerivAt_const x (-3:ℝ)).mul ((dA x).pow 3)).mul ((dM x).pow 3)).mul ((dU x).pow 3))).add ((((((hasDerivAt_const x (10:ℝ)).mul (dA x)).mul (dS x)).mul ((dM x).pow 3)).mul (dU x)).mul (dV x))).add (((dA x).mul ((dM x).pow 3)).mul (dW x))).congr_deriv
  unfold jet4
  dsimp
  ring

theorem jet4_bound (A S M U V W Y : ℝ→ℝ) (x : ℝ)
    (hA : |A x|≤1/100)
    (hS : |S x|≤1/100)
    (hM : |M x|≤2)
    (hU : |U x|≤1200)
    (hV : |V x|≤250000)
    (hW : |W x|≤70000000)
    (hY : |Y x|≤41000000000)
    : |jet4 A S M U V W Y x|≤10^13 := by
  unfold jet4
  exact ((aadd (aadd (aadd (aadd (aadd (aadd (aadd (aadd (aadd (aadd (aadd (aadd (aadd (aadd (aadd (aadd (amul (amul (amul (show |(60:ℝ)|≤60 by norm_num) (apow hS 3)) (apow hM 4)) (apow hU 4)) (amul (amul (amul (amul (show |(-38:ℝ)|≤38 by norm_num) hA) hS) (apow hM 4)) (apow hU 4))) (amul (amul (amul (amul (show |(-92:ℝ)|≤92 by norm_num) (apow hA 2)) hS) (apow hM 4)) (apow hU 4))) (amul (amul (amul (amul (show |(65:ℝ)|≤65 by norm_num) (apow hS 2)) (apow hM 4)) (apow hU 2)) hV)) (amul (amul (amul (show |(-2:ℝ)|≤2 by norm_num) hS) (apow hM 4)) (apow hU 4))) (amul (amul (amul (amul (show |(-13:ℝ)|≤13 by norm_num) hA) (apow hM 4)) (apow hU 2)) hV)) (amul (amul (amul (amul (show |(-32:ℝ)|≤32 by norm_num) (apow hA 2)) (apow hM 4)) (apow hU 2)) hV)) (amul (amul (amul (show |(7:ℝ)|≤7 by norm_num) hS) (apow hM 4)) (apow hV 2))) (amul (amul (amul (amul (show |(11:ℝ)|≤11 by norm_num) hS) (apow hM 4)) hU) hW)) (amul (apow hM 4) hY)) (amul (amul (amul (amul (show |(105:ℝ)|≤105 by norm_num) hA) (apow hS 3)) (apow hM 4)) (apow hU 4))) (amul (amul (amul (amul (show |(-57:ℝ)|≤57 by norm_num) (apow hA 3)) hS) (apow hM 4)) (apow hU 4))) (amul (amul (amul (amul (amul (show |(105:ℝ)|≤105 by norm_num) hA) (apow hS 2)) (apow hM 4)) (apow hU 2)) hV)) (amul (amul (amul (amul (show |(-19:ℝ)|≤19 by norm_num) (apow hA 3)) (apow hM 4)) (apow hU 2)) hV)) (amul (amul (amul (amul (show |(10:ℝ)|≤10 by norm_num) hA) hS) (apow hM 4)) (apow hV 2))) (amul (amul (amul (amul (amul (show |(15:ℝ)|≤15 by norm_num) hA) hS) (apow hM 4)) hU) hW)) (amul (amul hA (apow hM 4)) hY))).trans (by norm_num)
end MigrationGeometry.RestartDuhamel.ExactInitial.FourthChain
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.FourthChain.jet4_bound
