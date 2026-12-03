import SolitonClassification.MirrorAxisCollision
import Mathlib.Data.Int.GCD

noncomputable section
open Set Complex ClosedSimilarity.SixfoldSector
namespace ClosedSimilarity.SeamAnnulus

theorem integer_rotated_translate {z : ℝ → ℂ} {P γ : ℝ}
    (step : ∀s,z (s+P)=phase γ*z s) (n : ℤ) (s : ℝ) :
    z (s+(n:ℝ)*P)=phase ((n:ℝ)*γ)*z s := by
  have natStep (k : ℕ) (v : ℝ) : z (v+(k:ℝ)*P)=phase ((k:ℝ)*γ)*z v := by
    induction k with
    | zero => simp [phase]
    | succ k ih =>
      rw [Nat.cast_succ,show v+((k:ℝ)+1)*P=(v+(k:ℝ)*P)+P by ring,step,ih,
        show ((k:ℝ)+1)*γ=γ+(k:ℝ)*γ by ring,phase_add,mul_assoc]
  cases n with
  | ofNat k => simpa using natStep k s
  | negSucc k =>
    let m:ℝ:=(k:ℝ)+1
    have e:=natStep (k+1) (s+(-m)*P)
    rw [show ((k+1:ℕ):ℝ)=m by simp [m],show s+(-m)*P+m*P=s by ring] at e
    change z (s+((Int.negSucc k:ℤ):ℝ)*P)=phase (((Int.negSucc k:ℤ):ℝ)*γ)*z s
    rw [show ((Int.negSucc k:ℤ):ℝ)= -m by simp [m],e,←mul_assoc,←phase_add,
      show (-m)*γ+m*γ=0 by ring]
    simp [phase]

/-- A rational rotation in lowest terms generates all q equally spaced angles. -/
theorem rational_twist_grid {z : ℝ → ℂ} {P γ : ℝ}
    (step : ∀s,z (s+P)=phase γ*z s) {p q : ℕ} (cop : p.Coprime q) (hq : 0<q)
    (hol : (q:ℝ)*γ=(p:ℝ)*(2*Real.pi)) :
    ∀u∈range z,∀j : Fin q,phase ((j.val:ℝ)*(2*Real.pi/q))*u∈range z := by
  rintro _ ⟨s,rfl⟩ j
  let n:=(j.val:ℤ)*Nat.gcdA p q
  let m:= -(j.val:ℤ)*Nat.gcdB p q
  have bez : (1:ℤ)=(p:ℤ)*Nat.gcdA p q+(q:ℤ)*Nat.gcdB p q := by
    simpa only [cop.gcd_eq_one,Nat.cast_one] using Nat.gcd_eq_gcd_ab p q
  have rz : n*(p:ℤ)=(j.val:ℤ)+m*(q:ℤ) := by
    dsimp only [n,m];linear_combination -(j.val:ℤ)*bez
  have rel : (n:ℝ)*(p:ℝ)=(j.val:ℝ)+(m:ℝ)*(q:ℝ) := by exact_mod_cast rz
  have qq : (q:ℝ)≠0 := by exact_mod_cast hq.ne'
  have div : (q:ℝ)*(2*Real.pi/q)=2*Real.pi := by field_simp
  have angle : (n:ℝ)*γ=(j.val:ℝ)*(2*Real.pi/q)+(m:ℝ)*(2*Real.pi) := by
    apply (mul_right_inj' qq).mp
    linear_combination (n:ℝ)*hol+(2*Real.pi)*rel-(j.val:ℝ)*div
  refine ⟨s+(n:ℝ)*P,?_⟩
  rw [integer_rotated_translate step,angle,phase_full_turn]

end ClosedSimilarity.SeamAnnulus
#print axioms ClosedSimilarity.SeamAnnulus.rational_twist_grid
