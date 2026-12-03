import SolitonClassification.SharpJetExamples

noncomputable section
open Set
namespace ClosedSimilarity.JetSampling

structure Mark where
  dilation : ℝ
  rotation : ℝ
  point : RadialTurns.State

/-- A polynomial map in six real variables. -/
def markedJet (d : Mark) (j : Fin 9) : ℝ :=
  match j.val with
  | 0 => d.point 0
  | 1 => d.point 1
  | 2 => (-1/2:ℝ) * d.point 0^3 + (-1:ℝ) * d.dilation * d.point 2 + (-1:ℝ) * d.rotation * d.point 3
  | 3 => (-3/2:ℝ) * d.point 0^2 * d.point 1 + (-1:ℝ) * d.rotation * d.point 0 * d.point 2 + d.dilation * d.point 0 * d.point 3 + (-1:ℝ) * d.rotation
  | 4 => (3/4:ℝ) * d.point 0^5 + (5/2:ℝ) * d.dilation * d.point 0^2 * d.point 2 + (5/2:ℝ) * d.rotation * d.point 0^2 * d.point 3 + (-3:ℝ) * d.point 0 * d.point 1^2 + d.dilation * d.point 0 + (-1:ℝ) * d.rotation * d.point 1 * d.point 2 + d.dilation * d.point 1 * d.point 3
  | 5 => (27/4:ℝ) * d.point 0^4 * d.point 1 + (3:ℝ) * d.rotation * d.point 0^3 * d.point 2 + (-3:ℝ) * d.dilation * d.point 0^3 * d.point 3 + (5/2:ℝ) * d.rotation * d.point 0^2 + (12:ℝ) * d.dilation * d.point 0 * d.point 1 * d.point 2 + (12:ℝ) * d.rotation * d.point 0 * d.point 1 * d.point 3 + (-3:ℝ) * d.point 1^3 + (2:ℝ) * d.dilation * d.point 1 + d.dilation * d.rotation * d.point 2^2 + (-1:ℝ) * d.dilation^2 * d.point 2 * d.point 3 + d.rotation^2 * d.point 2 * d.point 3 + (-1:ℝ) * d.dilation * d.rotation * d.point 3^2
  | 6 => (-27/8:ℝ) * d.point 0^7 + (-63/4:ℝ) * d.dilation * d.point 0^4 * d.point 2 + (-63/4:ℝ) * d.rotation * d.point 0^4 * d.point 3 + (63/2:ℝ) * d.point 0^3 * d.point 1^2 + (-4:ℝ) * d.dilation * d.point 0^3 + (21:ℝ) * d.rotation * d.point 0^2 * d.point 1 * d.point 2 + (-21:ℝ) * d.dilation * d.point 0^2 * d.point 1 * d.point 3 + (17:ℝ) * d.rotation * d.point 0 * d.point 1 + (-13:ℝ) * d.dilation^2 * d.point 0 * d.point 2^2 + d.rotation^2 * d.point 0 * d.point 2^2 + (-28:ℝ) * d.dilation * d.rotation * d.point 0 * d.point 2 * d.point 3 + d.dilation^2 * d.point 0 * d.point 3^2 + (-13:ℝ) * d.rotation^2 * d.point 0 * d.point 3^2 + (21:ℝ) * d.dilation * d.point 1^2 * d.point 2 + (21:ℝ) * d.rotation * d.point 1^2 * d.point 3 + (-3:ℝ) * d.dilation^2 * d.point 2 + d.rotation^2 * d.point 2 + (-4:ℝ) * d.dilation * d.rotation * d.point 3
  | 7 => (-441/8:ℝ) * d.point 0^6 * d.point 1 + (-105/4:ℝ) * d.rotation * d.point 0^5 * d.point 2 + (105/4:ℝ) * d.dilation * d.point 0^5 * d.point 3 + (-97/4:ℝ) * d.rotation * d.point 0^4 + (-168:ℝ) * d.dilation * d.point 0^3 * d.point 1 * d.point 2 + (-168:ℝ) * d.rotation * d.point 0^3 * d.point 1 * d.point 3 + (189/2:ℝ) * d.point 0^2 * d.point 1^3 + (-33:ℝ) * d.dilation * d.point 0^2 * d.point 1 + (-49:ℝ) * d.dilation * d.rotation * d.point 0^2 * d.point 2^2 + (49:ℝ) * d.dilation^2 * d.point 0^2 * d.point 2 * d.point 3 + (-49:ℝ) * d.rotation^2 * d.point 0^2 * d.point 2 * d.point 3 + (49:ℝ) * d.dilation * d.rotation * d.point 0^2 * d.point 3^2 + (63:ℝ) * d.rotation * d.point 0 * d.point 1^2 * d.point 2 + (-63:ℝ) * d.dilation * d.point 0 * d.point 1^2 * d.point 3 + (-49:ℝ) * d.dilation * d.rotation * d.point 0 * d.point 2 + (5:ℝ) * d.dilation^2 * d.point 0 * d.point 3 + (-44:ℝ) * d.rotation^2 * d.point 0 * d.point 3 + (38:ℝ) * d.rotation * d.point 1^2 + (-55:ℝ) * d.dilation^2 * d.point 1 * d.point 2^2 + d.rotation^2 * d.point 1 * d.point 2^2 + (-112:ℝ) * d.dilation * d.rotation * d.point 1 * d.point 2 * d.point 3 + d.dilation^2 * d.point 1 * d.point 3^2 + (-55:ℝ) * d.rotation^2 * d.point 1 * d.point 3^2 + (-4:ℝ) * d.dilation * d.rotation
  | 8 => (441/16:ℝ) * d.point 0^9 + (1323/8:ℝ) * d.dilation * d.point 0^6 * d.point 2 + (1323/8:ℝ) * d.rotation * d.point 0^6 * d.point 3 + (-945/2:ℝ) * d.point 0^5 * d.point 1^2 + (171/4:ℝ) * d.dilation * d.point 0^5 + (-1449/4:ℝ) * d.rotation * d.point 0^4 * d.point 1 * d.point 2 + (1449/4:ℝ) * d.dilation * d.point 0^4 * d.point 1 * d.point 3 + (-303:ℝ) * d.rotation * d.point 0^3 * d.point 1 + (489/2:ℝ) * d.dilation^2 * d.point 0^3 * d.point 2^2 + (-99/2:ℝ) * d.rotation^2 * d.point 0^3 * d.point 2^2 + (588:ℝ) * d.dilation * d.rotation * d.point 0^3 * d.point 2 * d.point 3 + (-99/2:ℝ) * d.dilation^2 * d.point 0^3 * d.point 3^2 + (489/2:ℝ) * d.rotation^2 * d.point 0^3 * d.point 3^2 + (-1701/2:ℝ) * d.dilation * d.point 0^2 * d.point 1^2 * d.point 2 + (-1701/2:ℝ) * d.rotation * d.point 0^2 * d.point 1^2 * d.point 3 + (87:ℝ) * d.dilation^2 * d.point 0^2 * d.point 2 + (-93:ℝ) * d.rotation^2 * d.point 0^2 * d.point 2 + (180:ℝ) * d.dilation * d.rotation * d.point 0^2 * d.point 3 + (189:ℝ) * d.point 0 * d.point 1^4 + (-129:ℝ) * d.dilation * d.point 0 * d.point 1^2 + (-336:ℝ) * d.dilation * d.rotation * d.point 0 * d.point 1 * d.point 2^2 + (336:ℝ) * d.dilation^2 * d.point 0 * d.point 1 * d.point 2 * d.point 3 + (-336:ℝ) * d.rotation^2 * d.point 0 * d.point 1 * d.point 2 * d.point 3 + (336:ℝ) * d.dilation * d.rotation * d.point 0 * d.point 1 * d.point 3^2 + (5:ℝ) * d.dilation^2 * d.point 0 + (-44:ℝ) * d.rotation^2 * d.point 0 + (63:ℝ) * d.rotation * d.point 1^3 * d.point 2 + (-63:ℝ) * d.dilation * d.point 1^3 * d.point 3 + (-237:ℝ) * d.dilation * d.rotation * d.point 1 * d.point 2 + (7:ℝ) * d.dilation^2 * d.point 1 * d.point 3 + (-230:ℝ) * d.rotation^2 * d.point 1 * d.point 3 + (55:ℝ) * d.dilation^3 * d.point 2^3 + (-1:ℝ) * d.dilation * d.rotation^2 * d.point 2^3 + (167:ℝ) * d.dilation^2 * d.rotation * d.point 2^2 * d.point 3 + (-1:ℝ) * d.rotation^3 * d.point 2^2 * d.point 3 + (-1:ℝ) * d.dilation^3 * d.point 2 * d.point 3^2 + (167:ℝ) * d.dilation * d.rotation^2 * d.point 2 * d.point 3^2 + (-1:ℝ) * d.dilation^2 * d.rotation * d.point 3^3 + (55:ℝ) * d.rotation^3 * d.point 3^3
  | _ => 0

def markAt {a b L : ℝ} (u : PeriodicSupportProfile a b L) (s : ℝ) : Mark :=
  ⟨a,b,RadialTurns.state u s⟩

theorem physical_markedJet {a b L : ℝ} (u : PeriodicSupportProfile a b L) (s : ℝ) (j : Fin 9) :
    markedJet (markAt u s) j=sample u s j := by
  fin_cases j
  · exact congrFun (eval0 u).symm s
  · exact congrFun (eval1 u).symm s
  · exact congrFun (eval2 u).symm s
  · exact congrFun (eval3 u).symm s
  · exact congrFun (eval4 u).symm s
  · exact congrFun (eval5 u).symm s
  · exact congrFun (eval6 u).symm s
  · exact congrFun (eval7 u).symm s
  · exact congrFun (eval8 u).symm s

def regularMarks : Set Mark :=
  {d|0<d.dilation ∧ ∃j : Fin 9,j.val≠0 ∧ markedJet d j≠0}

theorem realize_mark (d : Mark) :
    ∃u : PeriodicSupportProfile d.dilation d.rotation 0,markAt u 0=d := by
  obtain ⟨u,hi⟩:=PhysicalFlow.realizes d.dilation d.rotation d.point
  refine ⟨u,?_⟩
  cases d with
  | mk a b z =>
    change Mark.mk a b (RadialTurns.state u 0)=Mark.mk a b z
    rw [hi]

private theorem nonconstant_of_active_mark {a b L : ℝ} (u : PeriodicSupportProfile a b L)
    {s : ℝ} (active : markAt u s∈regularMarks) : ∃x y,u.k x≠u.k y := by
  by_contra! same
  obtain ⟨j,jn,non⟩:=active.2
  have const : u.k=fun _=>u.k 0 := funext fun w=>same w 0
  apply non
  rw [physical_markedJet]
  dsimp only [sample]
  rw [const]
  obtain ⟨n,hn⟩:=Nat.exists_eq_succ_of_ne_zero jn
  simp [iteratedDeriv_const,hn]

theorem active_of_nonconstant {a b L : ℝ} (u : PeriodicSupportProfile a b L)
    (s : ℝ) (pos : 0<a) (non : ∃x y,u.k x≠u.k y) : markAt u s∈regularMarks := by
  refine ⟨pos,?_⟩
  by_contra! none
  have z (j : Fin 9) (hj : j.val≠0) : sample u s j=0 := by
    rw [←physical_markedJet]
    exact none j hj
  have z1:=z 1 (by decide)
  have z2:=z 2 (by decide)
  have z3:=z 3 (by decide)
  have z4:=z 4 (by decide)
  obtain ⟨x,y,ne⟩:=non
  by_cases k0 : sample u s 0=0
  · have line:=constant_of_four_zero_jets u pos s k0 z1 z2 z3
    exact ne ((line x).trans (line y).symm)
  · have circle:=constant_of_nonzero_flat_curvature u pos s k0 z1 z2 z3 z4
    exact ne ((circle x).trans (circle y).symm)

/-- The polynomial nine-coordinate map is injective on the nonconstant
positive-dilation marked states. -/
theorem injective_on_regular_marks : InjOn markedJet regularMarks := by
  intro d hd e _ same
  obtain ⟨u,fu⟩:=realize_mark d
  obtain ⟨v,fv⟩:=realize_mark e
  have ju (j : Fin 9) : sample u 0 j=sample v 0 j := by
    rw [←physical_markedJet u 0 j,←physical_markedJet v 0 j,fu,fv]
    exact congrFun same j
  have active : markAt u 0∈regularMarks := by rw [fu]; exact hd
  have non:=nonconstant_of_active_mark u active
  obtain ⟨ad,bd,all⟩:=global_support_identified_by_eight_jet u hd.1 non v 0 0
    (fun j hj=>ju ⟨j,by omega⟩)
  have init:=all 0
  rw [zero_add] at init
  have up : RadialTurns.state u 0=d.point := congrArg Mark.point fu
  have vp : RadialTurns.state v 0=e.point := congrArg Mark.point fv
  have pe:=up.symm.trans (init.trans vp)
  cases d; cases e; congr

#print axioms injective_on_regular_marks
end ClosedSimilarity.JetSampling
