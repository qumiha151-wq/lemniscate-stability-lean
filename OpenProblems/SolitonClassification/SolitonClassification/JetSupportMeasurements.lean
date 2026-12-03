import SolitonClassification.EightJetIdentification

noncomputable section
namespace ClosedSimilarity.JetSampling
variable {a b L : ℝ} (u : PeriodicSupportProfile a b L)

def normalForce (z : ℕ→ℝ) : ℝ := z 2+z 0^3/2
def transverse (u : PeriodicSupportProfile a b L) (s : ℝ) := a*u.q s-b*u.p s

/- At a curvature zero of order m the (m+1)-st force derivative recovers
the transverse support. The lower-order terms vanish at that zero. -/
theorem force0 (s : ℝ) : normalForce (sample u s)= -a*u.p s-b*u.q s := by
  simp only [normalForce,sample,eval0,eval2,coordinate0,coordinate2]
  ring

theorem transverse0 (s : ℝ) : sample u s 3+(3/2:ℝ)*sample u s 0^2*sample u s 1+b
    =sample u s 0*transverse u s := by
  simp only [sample,eval0,eval1,eval3,coordinate0,coordinate1,coordinate3,transverse]
  ring

theorem transverse1 (s : ℝ) (hk : sample u s 0=0) :
    sample u s 4=sample u s 1*transverse u s := by
  change u.k s=0 at hk
  simp only [sample,eval1,eval4,coordinate1,coordinate4,transverse,hk]
  ring

theorem transverse2 (s : ℝ) (hk : sample u s 0=0) (hv : sample u s 1=0) :
    sample u s 5=sample u s 2*transverse u s := by
  change u.k s=0 at hk
  simp only [sample,eval1,coordinate1] at hv
  simp only [sample,eval2,eval5,coordinate2,coordinate5,transverse,hk,hv]
  ring

theorem transverse3 (s : ℝ) (hk : sample u s 0=0) (hv : sample u s 1=0) (h2 : sample u s 2=0) :
    sample u s 6=sample u s 3*transverse u s := by
  change u.k s=0 at hk
  simp only [sample,eval1,coordinate1] at hv
  simp only [sample,eval2,coordinate2,hk] at h2
  simp only [sample,eval3,eval6,coordinate3,coordinate6,transverse,hk,hv]
  linear_combination 3*a*h2

theorem support_identified_by_six_jets (pos : 0<a) (non : ∃x y,u.k x≠u.k y)
    {M : ℝ} (v : PeriodicSupportProfile a b M) (s t : ℝ)
    (same : ∀j≤6,sample u s j=sample v t j) : RadialTurns.state u s=RadialTurns.state v t := by
  have e0:=same 0 (by decide)
  have e1:=same 1 (by decide)
  have e2:=same 2 (by decide)
  have e3:=same 3 (by decide)
  have e4:=same 4 (by decide)
  have e5:=same 5 (by decide)
  have e6:=same 6 (by decide)
  have nf : normalForce (sample u s)=normalForce (sample v t) := by simp only [normalForce,e0,e2]
  rw [force0,force0] at nf
  have th : transverse u s=transverse v t := by
    by_cases k0 : sample u s 0=0
    · have k0v : sample v t 0=0 := e0 ▸ k0
      by_cases k1 : sample u s 1=0
      · have k1v : sample v t 1=0 := e1 ▸ k1
        by_cases k2 : sample u s 2=0
        · have k2v : sample v t 2=0 := e2 ▸ k2
          have nz : sample u s 3≠0 := by
            intro z
            have line:=constant_of_four_zero_jets u pos s k0 k1 k2 z
            obtain ⟨x,y,n⟩:=non
            exact n ((line x).trans (line y).symm)
          have h:=transverse3 u s k0 k1 k2
          rw [e6,transverse3 v t k0v k1v k2v,←e3] at h
          exact (mul_left_cancel₀ nz h).symm
        · have h:=transverse2 u s k0 k1
          rw [e5,transverse2 v t k0v k1v,←e2] at h
          exact (mul_left_cancel₀ k2 h).symm
      · have h:=transverse1 u s k0
        rw [e4,transverse1 v t k0v,←e1] at h
        exact (mul_left_cancel₀ k1 h).symm
    · have h:=transverse0 u s
      rw [e3,e0,e1,transverse0 v t,←e0] at h
      exact (mul_left_cancel₀ k0 h).symm
  dsimp only [transverse] at th
  have den : a^2+b^2≠0 := by positivity
  have pp : u.p s=v.p t := sub_eq_zero.mp ((mul_eq_zero.mp
    (show (a^2+b^2)*(u.p s-v.p t)=0 from by linear_combination -a*nf-b*th)).resolve_left den)
  have qq : u.q s=v.q t := sub_eq_zero.mp ((mul_eq_zero.mp
    (show (a^2+b^2)*(u.q s-v.q t)=0 from by linear_combination -b*nf+a*th)).resolve_left den)
  have kv : u.v s=v.v t := by simpa only [sample,eval1,coordinate1] using e1
  ext i
  fin_cases i
  · exact e0
  · exact kv
  · exact pp
  · exact qq

theorem global_support_identified_by_eight_jet (pos : 0<a) (non : ∃x y,u.k x≠u.k y)
    {A B M : ℝ} (v : PeriodicSupportProfile A B M) (s t : ℝ)
    (same : ∀j≤8,iteratedDeriv j u.k s=iteratedDeriv j v.k t) :
    a=A ∧ b=B ∧ ∀r,RadialTurns.state u (r+s)=RadialTurns.state v (r+t) := by
  obtain ⟨rfl,rfl⟩:=rates_identified_by_eight_jet u pos non v s t same
  have init:=support_identified_by_six_jets u pos non v s t (fun j hj=>same j (by omega))
  have eq:=RadialTurns.state_unique
    (f:=fun r=>RadialTurns.state u (r+s)) (g:=fun r=>RadialTurns.state v (r+t))
    (fun r=>(RadialTurns.state_deriv u (r+s)).comp_add_const r s)
    (fun r=>(RadialTurns.state_deriv v (r+t)).comp_add_const r t)
    (t:=0) (by simpa only [zero_add] using init)
  exact ⟨rfl,rfl,congrFun eq⟩

#print axioms support_identified_by_six_jets
#print axioms global_support_identified_by_eight_jet
end ClosedSimilarity.JetSampling
