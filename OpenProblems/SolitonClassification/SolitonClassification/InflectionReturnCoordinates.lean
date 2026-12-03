import SolitonClassification.OrientedInflectionSection
import SolitonClassification.InflectionJetRates

noncomputable section
namespace ClosedSimilarity.InflectionSection
open JetSampling

abbrev Data := Fin 4→ℝ
def mark {b L : ℝ} (u : PeriodicSupportProfile 1 b L) (s : ℝ) : Data :=
  ![sample u s 1,sample u s 2,sample u s 3,sample u s 4]
def pitch (d : Data) := -d 2
def normal (d : Data) := (-d 1-pitch d*(d 3/d 0))/(1+(pitch d)^2)
def tangent (d : Data) := (-(pitch d)*d 1+d 3/d 0)/(1+(pitch d)^2)
def initial (d : Data) : RadialTurns.State := ![0,d 0,normal d,tangent d]

theorem recover {b L : ℝ} (u : PeriodicSupportProfile 1 b L) (s : ℝ)
    (zero : u.k s=0) (non : u.v s≠0) :
    pitch (mark u s)=b ∧ initial (mark u s)=RadialTurns.state u s := by
  have k₀ : sample u s 0=0:=zero
  have k₁ : sample u s 1=u.v s:=by simp only [sample,eval1,coordinate1]
  have spin : pitch (mark u s)=b:=(rotation_at_inflection u s k₀).symm
  refine ⟨spin,?_⟩
  have F:=force0 u s
  simp only [normalForce,k₀,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_div,add_zero,neg_one_mul] at F
  have H:=transverse1 u s k₀
  have nr : sample u s 1≠0:=k₁ ▸ non
  have ratio : sample u s 4/sample u s 1=u.q s-b*u.p s := by
    rw [H,mul_div_cancel_left₀ _ nr]
    simp only [transverse,one_mul]
  have den : 1+b^2≠0:=by positivity
  have p : normal (mark u s)=u.p s := by
    unfold normal
    rw [spin]
    change (-(sample u s 2)-b*(sample u s 4/sample u s 1))/(1+b^2)=u.p s
    rw [ratio,F]
    apply (div_eq_iff den).mpr
    ring
  have q : tangent (mark u s)=u.q s := by
    unfold tangent
    rw [spin]
    change (-b*(sample u s 2)+sample u s 4/sample u s 1)/(1+b^2)=u.q s
    rw [ratio,F]
    apply (div_eq_iff den).mpr
    ring
  funext i
  fin_cases i
  · exact zero.symm
  · exact k₁
  · exact p
  · exact q

theorem realizes (d : Data) (pos : 0<d 0) :
    ∃u : PeriodicSupportProfile 1 (pitch d) 0,
      u.k 0=0 ∧ 0<u.v 0 ∧ mark u 0=d := by
  obtain ⟨u,seed⟩:=PhysicalFlow.realizes 1 (pitch d) (initial d)
  have k : u.k 0=0:=congrFun seed 0
  have v : u.v 0=d 0:=congrFun seed 1
  have p : u.p 0=normal d:=congrFun seed 2
  have q : u.q 0=tangent d:=congrFun seed 3
  have k₀ : sample u 0 0=0:=k
  have k₁ : sample u 0 1=d 0:=by simpa only [sample,eval1,coordinate1] using v
  have den : 1+(pitch d)^2≠0:=by positivity
  refine ⟨u,k,v ▸ pos,?_⟩
  funext i
  fin_cases i
  · exact k₁
  · have F:=force0 u 0
    change sample u 0 2=d 1
    simp only [normalForce,k₀,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_div,add_zero,neg_one_mul,p,q] at F
    rw [F]
    dsimp only [normal,tangent]
    field_simp
    ring
  · have h:=rotation_at_inflection u 0 k₀
    change sample u 0 3=d 2
    dsimp only [pitch] at h
    exact (neg_inj.mp h).symm
  · change sample u 0 4=d 3
    rw [transverse1 u 0 k₀,k₁]
    dsimp only [transverse]
    rw [p,q]
    dsimp only [normal,tangent]
    field_simp [pos.ne']
    ring

theorem same_mark {b B L M : ℝ} (u : PeriodicSupportProfile 1 b L) (v : PeriodicSupportProfile 1 B M)
    (s t : ℝ) (ku : u.k s=0) (kv : v.k t=0) (vu : u.v s≠0) (vv : v.v t≠0)
    (same : mark u s=mark v t) :
    b=B ∧ ∀r,RadialTurns.state u (r+s)=RadialTurns.state v (r+t) := by
  obtain ⟨bu,eu⟩:=recover u s ku vu
  obtain ⟨bv,ev⟩:=recover v t kv vv
  have rates : b=B:=bu.symm.trans ((congrArg pitch same).trans bv)
  subst B
  have init:=eu.symm.trans ((congrArg initial same).trans ev)
  have all:=RadialTurns.state_unique
    (f:=fun r=>RadialTurns.state u (r+s)) (g:=fun r=>RadialTurns.state v (r+t))
    (fun r=>(RadialTurns.state_deriv u (r+s)).comp_add_const r s)
    (fun r=>(RadialTurns.state_deriv v (r+t)).comp_add_const r t)
    (t:=0) (by simpa only [zero_add] using init)
  exact ⟨rfl,congrFun all⟩

#print axioms recover
#print axioms realizes
#print axioms same_mark
end ClosedSimilarity.InflectionSection
