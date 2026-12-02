import Migration.MaterialRecrossing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
open Set
namespace MigrationGeometry.MaterialRecrossing

private theorem many_cos_values {A : ℝ→ℝ} {a b : ℝ} (ab : a≤b)
    (ca : ContinuousOn A (Icc a b)) (n : ℕ) (rise : (n:ℝ)*(2*Real.pi)≤A b-A a) (target : ℝ) :
    ∃s : Fin n→ℝ,Function.Injective s ∧ ∀i,s i∈Ico a b ∧ Real.cos (A (s i))=Real.cos target := by
  have pp : (0:ℝ)<2*Real.pi := by positivity
  obtain ⟨w,hw,ew⟩ := Real.cos_periodic.exists_mem_Ico pp target (A a)
  let v := fun i : Fin n=>w+(i.val:ℝ)*(2*Real.pi)
  have hit (i : Fin n) : ∃s∈Ico a b,A s=v i := by
    have sn : i.val+1≤n := i.isLt
    have le : (i.val:ℝ)+1≤n := by exact_mod_cast sn
    have upper : v i < A b := by
      dsimp [v]
      linarith [hw.2,mul_le_mul_of_nonneg_right le pp.le]
    have lower : A a≤v i := by
      dsimp [v];exact hw.1.trans (le_add_of_nonneg_right (by positivity))
    obtain ⟨u,hu,eu⟩ := intermediate_value_Icc ab ca (show v i∈Icc (A a) (A b) from ⟨lower,upper.le⟩)
    exact ⟨u,⟨hu.1,lt_of_le_of_ne hu.2 (fun e=>upper.ne (e ▸ eu).symm)⟩,eu⟩
  choose s sm se using hit
  refine ⟨s,?_,fun i=>⟨sm i,?_⟩⟩
  · intro i j ij
    have eq := (se i).symm.trans ((congrArg A ij).trans (se j))
    have ca : (i.val:ℝ)=(j.val:ℝ) := (mul_right_cancel₀ pp.ne' (add_left_cancel eq))
    exact Fin.ext (by exact_mod_cast ca)
  · rw [se i]
    exact ((Real.cos_periodic.nat_mul i.val) w).trans ew.symm

private theorem contact {x y z w F g R : ℝ} (gp : 0<g) (rp : 0<R)
    (unit : x^2+y^2=1) (re : R*z=F*x) (im : R*w=g*y)
    (anti : w= -y) : y=0 ∧ (z=x→F=R) ∧ (z= -x→F= -R) := by
  rw [anti] at im
  have eq : (R+g)*y=0 := by linarith
  have yz : y=0 := (mul_eq_zero.mp eq).resolve_left (add_pos rp gp).ne'
  have xnz : x≠0 := by intro e; nlinarith only [unit,yz,e]
  refine ⟨yz,?_,?_⟩
  · intro same; rw [same] at re; exact (mul_right_cancel₀ xnz re).symm
  · intro opp; rw [opp,mul_neg,←neg_mul] at re; exact (mul_right_cancel₀ xnz re).symm

/-- Each positive winding of the sum of the spatial and level tangent angles
gives a different horizontal contact at positive force. -/
theorem positive_turn_contacts {θ ψ F g R : ℝ→ℝ} {a b : ℝ} (ab : a≤b)
    (ct : ContinuousOn θ (Icc a b)) (cp : ContinuousOn ψ (Icc a b))
    (n : ℕ) (deg : (n:ℝ)*(2*Real.pi)≤(θ b+ψ b)-(θ a+ψ a))
    (gp : ∀u∈Ico a b,0<g u) (rp : ∀u∈Ico a b,0<R u)
    (re : ∀u∈Ico a b,R u*Real.cos (ψ u)=F u*Real.cos (θ u))
    (im : ∀u∈Ico a b,R u*Real.sin (ψ u)=g u*Real.sin (θ u)) :
    ∃s : Fin n→ℝ,Function.Injective s ∧ ∀i,s i∈Ico a b ∧ Real.sin (θ (s i))=0 ∧ 0<F (s i) := by
  obtain ⟨s,inj,hit⟩ := many_cos_values ab (ct.add cp) n deg 0
  refine ⟨s,inj,?_⟩;intro i
  obtain ⟨mem,c⟩ := hit i
  change Real.cos (θ (s i)+ψ (s i))=Real.cos 0 at c
  rw [Real.cos_add,Real.cos_zero] at c
  have t := Real.sin_sq_add_cos_sq (θ (s i))
  have p := Real.sin_sq_add_cos_sq (ψ (s i))
  have anti : Real.sin (ψ (s i))= -Real.sin (θ (s i)) := by
    nlinarith [sq_nonneg (Real.cos (θ (s i))-Real.cos (ψ (s i))),sq_nonneg (Real.sin (θ (s i))+Real.sin (ψ (s i)))]
  have same : Real.cos (ψ (s i))=Real.cos (θ (s i)) := by
    nlinarith [sq_nonneg (Real.cos (θ (s i))-Real.cos (ψ (s i))),sq_nonneg (Real.sin (θ (s i))+Real.sin (ψ (s i)))]
  have ans := contact (gp _ mem) (rp _ mem) (by nlinarith only [t]) (re _ mem) (im _ mem) anti
  exact ⟨mem,ans.1,(ans.2.1 same) ▸ rp _ mem⟩

/-- Each positive winding of the difference of the two angles gives a
different horizontal contact at negative force. -/
theorem negative_turn_contacts {θ ψ F g R : ℝ→ℝ} {a b : ℝ} (ab : a≤b)
    (ct : ContinuousOn θ (Icc a b)) (cp : ContinuousOn ψ (Icc a b))
    (n : ℕ) (deg : (n:ℝ)*(2*Real.pi)≤(θ b-ψ b)-(θ a-ψ a))
    (gp : ∀u∈Ico a b,0<g u) (rp : ∀u∈Ico a b,0<R u)
    (re : ∀u∈Ico a b,R u*Real.cos (ψ u)=F u*Real.cos (θ u))
    (im : ∀u∈Ico a b,R u*Real.sin (ψ u)=g u*Real.sin (θ u)) :
    ∃s : Fin n→ℝ,Function.Injective s ∧ ∀i,s i∈Ico a b ∧ Real.sin (θ (s i))=0 ∧ F (s i)<0 := by
  obtain ⟨s,inj,hit⟩ := many_cos_values ab (ct.sub cp) n deg Real.pi
  refine ⟨s,inj,?_⟩;intro i
  obtain ⟨mem,c⟩ := hit i
  change Real.cos (θ (s i)-ψ (s i))=Real.cos Real.pi at c
  rw [Real.cos_sub,Real.cos_pi] at c
  have t := Real.sin_sq_add_cos_sq (θ (s i))
  have p := Real.sin_sq_add_cos_sq (ψ (s i))
  have anti : Real.sin (ψ (s i))= -Real.sin (θ (s i)) := by
    nlinarith [sq_nonneg (Real.cos (θ (s i))+Real.cos (ψ (s i))),sq_nonneg (Real.sin (θ (s i))+Real.sin (ψ (s i)))]
  have opp : Real.cos (ψ (s i))= -Real.cos (θ (s i)) := by
    nlinarith [sq_nonneg (Real.cos (θ (s i))+Real.cos (ψ (s i))),sq_nonneg (Real.sin (θ (s i))+Real.sin (ψ (s i)))]
  have ans := contact (gp _ mem) (rp _ mem) (by nlinarith only [t]) (re _ mem) (im _ mem) anti
  exact ⟨mem,ans.1,(ans.2.2 opp) ▸ neg_neg_of_pos (rp _ mem)⟩

end MigrationGeometry.MaterialRecrossing
#print axioms MigrationGeometry.MaterialRecrossing.positive_turn_contacts
#print axioms MigrationGeometry.MaterialRecrossing.negative_turn_contacts

