import Certified.Edge

/-!
Exact sample computations for the two examples in the written proof.
Here 0, 1 and 2 encode the three radii 1, 2 and 3. Each raw transfer
has an offset of 10000 and each integer balance is in units of 10⁻⁵.
-/
noncomputable section
namespace FanExamples
open Real Disk123 Disk123.Table Finset

def unit {n : ℕ} (w u : Fin n → Letter) : Crown (Fin n) := ⟨0,w,u,finRotate n⟩

def share (j k : Letter) : ℤ :=
  let p := pair j k
  if p = 1 then 538 else if p = 2 then -1232 else if p = 3 then -1852 else
  if p = 4 then -1530 else if p = 6 then -4971 else -8942

lemma share_eq (j k : Letter) :
    allocation (R 0) (R j) (R k) = (share j k : ℝ)/100000 := by
  fin_cases j <;> fin_cases k <;> norm_num [share,pair,allocation,pairRow,R]

def scaled {n : ℕ} (C : Crown (Fin n)) (z : Fin n) : ℤ :=
  share (C.w z) (C.w (C.next z)) + raw (C.patch z) - 10000

def bill {n : ℕ} (C : Crown (Fin n)) := ∑ z, scaled C z

lemma bill_eq {n : ℕ} (C : Crown (Fin n)) (h : C.i = 0) :
    C.balance = (bill C : ℝ)/100000 := by
  rw [Crown.balance,bill,Int.cast_sum,Finset.sum_div]
  apply sum_congr rfl
  intro z _
  rw [Crown.cost,h,share_eq]
  unfold W scaled
  push_cast
  ring

def alt := unit ![1,2,1,2] (fun _ => 2)
def grouped := unit ![1,1,2,2] (fun _ => 2)

theorem entries :
    raw (alt.patch 0) = 13442 ∧ raw (alt.patch 1) = 16500 ∧
    raw (alt.patch 2) = 13442 ∧ raw (alt.patch 3) = 16500 := by decide +kernel

theorem unit_center :
    alt.balance = 0 ∧ alt.defect = 0 ∧ grouped.balance = -2078/100000 ∧
    grouped.defect = 2*π - (arccos (1/9) + π + arccos (-1/8)) ∧ grouped.defect < 0 := by
  have a : bill alt = 0 := by rw [bill,Fin.sum_univ_four]; decide +kernel
  have b : bill grouped = -2078 := by rw [bill,Fin.sum_univ_four]; decide +kernel
  have r : θ 0 1 2 = π/2 := by norm_num [θ,R,ang,cosine,arccos_zero]
  have t : θ 0 2 1 = π/2 := by norm_num [θ,R,ang,cosine,arccos_zero]
  have H : grouped.defect = 2*π - (arccos (1/9) + π + arccos (-1/8)) := by
    rw [Crown.defect,Fin.sum_univ_four]
    change 2*π - (θ 0 1 1 + θ 0 1 2 + θ 0 2 2 + θ 0 2 1) = _
    rw [r,t]
    norm_num [θ,R,ang,cosine]
    ring
  refine ⟨?_,?_,?_,H,?_⟩
  · rw [bill_eq alt rfl,a]; norm_num
  · rw [Crown.defect,Fin.sum_univ_four]
    change 2*π - (θ 0 1 2 + θ 0 2 1 + θ 0 1 2 + θ 0 2 1) = _
    rw [r,t]; ring
  · rw [bill_eq grouped rfl,b]; norm_num
  · have h : arccos (1/8) < arccos (1/9) :=
      strictAntiOn_arccos (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc]) (by norm_num)
    rw [H,neg_div,arccos_neg]; linarith

def E : Mark := ⟨5,unit ![0,0,2,2,0] ![2,0,0,0,2],0⟩
def O : Mark := ⟨4,unit ![0,0,2,2] ![0,1,0,1],0⟩

theorem balances : E.c.balance = -0.11070 ∧ O.c.balance = -0.12590 := by
  have a : bill E.c = -11070 := by decide +kernel
  have b : bill O.c = -12590 := by decide +kernel
  rw [bill_eq E.c rfl,bill_eq O.c rfl,a,b]
  norm_num

theorem records :
    E.ok ∧ O.ok ∧ E.t = ⟨0,0,0,0,2,2,2,2⟩ ∧
    (O.t.i,O.t.k,O.t.j,O.t.l,O.t.b,O.t.d) = (0,2,0,0,2,0) ∧
    E.A = (2,0) ∧ O.X = (1,2) ∧ E.A ≠ O.X := by
  have lo : ∀ j k : Letter, angleFloor (R 0) (R j) (R k) ≤ 1.13 := by
    intro j k
    fin_cases j <;> fin_cases k <;> norm_num [angleFloor,pairRow,R]
  have ok {n : ℕ} (w u : Fin n → Letter) (hn : n ≤ 5) : (unit w u).feasible := by
    have h := sum_le_sum (s:=univ) (fun z _ => lo (w z) (w ((finRotate n) z)))
    refine le_trans h ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith only [show (n:ℝ) ≤ 5 by exact_mod_cast hn,pi_gt_d2]
  exact ⟨⟨by decide,rfl,ok _ _ le_rfl⟩,⟨by decide,rfl,ok _ _ (by decide)⟩,
    rfl,rfl,rfl,rfl,by decide +kernel⟩

def a := arccos (1/4)
def b := arccos (-1/8)
def t := π/3
def r := arccos (21/40)
def g := 2*(t-r)
def D := 2*a+b-4*t
def F := 5*t-2*a-b

lemma base : ang 2 2 2 = t := by
  have H := (show Tri 2 2 2 by constructor <;> norm_num).angle_sum
  unfold t; linarith

lemma angles : E.c.defect = -D ∧ O.c.defect = F := by
  have s : θ 0 0 0 = t := by norm_num [θ,R,base]
  have u : θ 0 0 2 = a := by norm_num [θ,R,ang,cosine,a]
  have v : θ 0 2 0 = a := by norm_num [θ,R,ang,cosine,a]
  have w : θ 0 2 2 = b := by norm_num [θ,R,ang,cosine,b]
  change 2*π - (∑ i : Fin 5, E.c.angle i) = -D ∧ 2*π - (∑ i : Fin 4, O.c.angle i) = F
  erw [Fin.sum_univ_five,Fin.sum_univ_four]
  change 2*π - (θ 0 0 0 + θ 0 0 2 + θ 0 2 2 + θ 0 2 0 + θ 0 0 0) = -D ∧
    2*π - (θ 0 0 0 + θ 0 0 2 + θ 0 2 2 + θ 0 2 0) = F
  rw [s,u,v,w,D,F,t]
  constructor <;> ring

lemma angle_bounds :
    1.31811607 ≤ a ∧ a ≤ 1.31811608 ∧ 1.69612415 ≤ b ∧ b ≤ 1.69612416 ∧
    1.01808121 ≤ r ∧ r ≤ 1.01808122 := by
  have u := Word.angle_bounds 0 0 2
  have v := Word.angle_bounds 0 2 2
  have w : 1.01808121 ≤ r := by
    apply Taylor.lower 4 (by norm_num) (by linarith [pi_gt_d2])
    norm_num [Taylor.C,Nat.factorial]
  have x : r ≤ 1.01808122 := by
    apply Taylor.upper 4 (by norm_num) (by linarith [pi_gt_d2])
    norm_num [Taylor.C,Nat.factorial]
  norm_num [Word.d,Word.turn,Word.pairAt,pair,θ,ang,cosine,R] at u v
  refine ⟨?_,?_,?_,?_,w,x⟩ <;> norm_num [a,b] <;> linarith

lemma bounds :
    0.0582326 < g ∧ g < 0.0582328 ∧
    0.1435660 < D ∧ D < 0.1435662 ∧ 0.9036313 < F ∧ F < 0.9036316 := by
  obtain ⟨u,v,w,x,y,z⟩ := angle_bounds
  unfold g D F t
  have p := pi_gt_d20
  have q := pi_lt_d20
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem responses :
    rhoMinus 0 0 0 (1/10) + rhoMinus 0 0 0 (1/10) = g ∧ vartheta 0 0 0 (1/10) = g := by
  obtain ⟨_,_,_,_,y,z⟩ := angle_bounds
  have br : ang (2+1/10) 2 2 = r := by norm_num [ang,cosine,r]
  have cr : ang 2 (2+1/10) 2 = π - 2*r := by
    have h := (show Tri (2+1/10) 2 2 by constructor <;> norm_num).angle_sum
    linarith only [h,br]
  have p := pi_gt_d20
  have x : R 0 + R 0 = 2 := by norm_num [R]
  have u : angleFloor (R 0) (R 0) (R 0) = 0.520 := by norm_num [R,angleFloor,pairRow]
  have et : r ≤ t := by unfold t; linarith
  have mt : t ≤ π - 2*r := by unfold t; linarith
  unfold rhoMinus loss vartheta opposite g
  rw [x,u,base,br,cr,max_eq_left (by linarith : 0.520 ≤ r),
    max_eq_right (sub_nonneg.mpr et),
    min_eq_left (by linarith : π - 2*r ≤ π - 0.520 - 0.520),
    max_eq_right (sub_nonneg.mpr mt)]
  unfold t; constructor <;> ring

theorem payments :
    E.endPay (1/10) = 0.11070*(g/D) ∧ O.oppPay (1/10) = 0.12590*(g/F) := by
  obtain ⟨_,h,w,_,z,_⟩ := bounds
  have p : 0 < D := by linarith
  have q : 0 < F := by linarith
  have e : E.c.radial E.z (1/10) = g := by
    dsimp only [Crown.radial]
    rw [ite_eq_left (show E.c.defect < 0 by rw [angles.1]; linarith)]
    exact responses.1
  have o : O.c.diagonal O.z (1/10) = g := by
    rw [Crown.diagonal,ite_eq_right (show ¬ O.c.defect < 0 by rw [angles.2]; linarith)]
    exact responses.2
  rw [Mark.endPay,Mark.oppPay,e,o,Crown.pay,Crown.pay,
      ite_eq_right (show ¬ (E.c.i.val ≠ 0 ∧ _) from fun u => u.1 rfl),
      ite_eq_right (show ¬ (O.c.i.val ≠ 0 ∧ _) from fun u => u.1 rfl)]
  rw [balances.1,balances.2,angles.1,angles.2,payment,payment,
      ite_eq_right (neg_ne_zero.mpr p.ne'),ite_eq_right q.ne',abs_neg,abs_of_pos p,abs_of_pos q,
      min_eq_right ((div_le_one p).mpr (by linarith : g ≤ D)),
      min_eq_right ((div_le_one q).mpr (by linarith : g ≤ F))]
  norm_num

/-- Strict obstruction if independent maximization ignores the common labels. -/
theorem independent :
    0.10602 < 2*(E.endPay (1/10) + O.oppPay (1/10)) := by
  obtain ⟨a₁,_,d₀,d₁,f₀,f₁⟩ := bounds
  have x : 0.04490 < 0.11070*(g/D) := by
    rw [← mul_div_assoc,lt_div_iff₀ (by linarith : 0 < D)]
    linarith
  have y : 0.008113 < 0.12590*(g/F) := by
    rw [← mul_div_assoc,lt_div_iff₀ (by linarith : 0 < F)]
    linarith
  rw [payments.1,payments.2]
  linarith only [x,y]

theorem budget :
    2*Power.pricing.f 0 0 0 (1/10) - (1/10)/10000 = 0.10087 := by
  have h : Power.entry 0 2 = 5044 := by decide +kernel
  change 2*Power.curve 0 (1/10) - _ = _
  norm_num [Power.curve,h]

open Disk123.Fan Disk123.Catalog

/-- At the single gap h = 1/10 the common response is below 0.0582328.
These endpoint and opposite bounds use the scale 10⁸. The joint bound
uses the product scale 10¹⁶. -/
def cap : Limits :=
  ⟨false,⟨5823280,0⟩,⟨5823280,0⟩,5823280,5823280,905900000000000⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 65536 in
lemma shared : Catalog.bind (estimate cap E.t) cap.price.toNat := by decide +kernel

lemma response_bound : EndOK cap.first (1/10) E.t cap.x ∧
    vartheta 0 0 0 (1/10) ≤ Fixed.r cap.z * factor cap.first (1/10) := by
  have z : rhoPlus 0 0 0 (1/10) = 0 := by norm_num [rhoPlus,surplus,R]
  have w : g < 0.0582328 := bounds.2.1
  change ((rhoMinus 0 0 0 (1/10) + rhoMinus 0 0 0 (1/10) ≤ _) ∧
    (rhoPlus 0 0 0 (1/10) + rhoPlus 0 0 0 (1/10) ≤ _)) ∧ _
  rw [responses.1,responses.2,z]
  norm_num [cap,factor,Fixed.r]
  linarith only [w]

/-- This single-gap test keeps all shared labels. It gives a stronger
bound than the short hand calculation in the written proof. -/
theorem compatible (x y z w : Mark) (xok : x.ok) (yok : y.ok) (zok : z.ok) (wok : w.ok)
    (rec : x.t = E.t) (p : Matched x y w) (q : Matched y x z) :
    x.endPay (1/10) + y.endPay (1/10) + z.oppPay (1/10) + w.oppPay (1/10)
      ≤ 0.09059 := by
  let f := costs Word.generated cap x.t
  have hn : Natural cap := by unfold Natural cap; decide +kernel
  have eq := estimate_ok (envelope all_requests) x.t hn
  have joint : Fan.joint f cap.price := bind_ok eq (by decide +kernel) (by rw [rec]; exact shared)
  have hh := joint_sound joint x.A x.B y.A y.B
  have h : 0 ≤ (1:ℝ)/10 := by norm_num
  have u : x.endPay (1/10) ≤ cash (f.x (Word.row x.A x.B))*factor cap.first (1/10) :=
    radial_bound xok h (by rw [rec]; exact response_bound.1) (.inr rfl)
  have v : y.endPay (1/10) ≤ cash (f.y (Word.row y.A y.B))*factor cap.first (1/10) := by
    dsimp only [f,costs]
    rw [← p.reverse]
    exact radial_bound yok h (by rw [p.reverse,rec]; exact response_bound.1) (.inr rfl)
  have s : z.oppPay (1/10) ≤ cash (f.z (Word.row y.B x.A))*factor cap.first (1/10) := by
    dsimp only [f,costs]
    rw [← p.reverse,← rows q]
    exact opp_bound zok h (by rw [q.center,q.first,q.second,p.reverse,rec]; exact response_bound.2)
      (by rw [q.left,q.right]; exact .inr rfl)
  have t : w.oppPay (1/10) ≤ cash (f.t (Word.row x.B y.A))*factor cap.first (1/10) := by
    dsimp only [f,costs]
    rw [← rows p]
    exact opp_bound wok h (by rw [p.center,p.first,p.second,rec]; exact response_bound.2)
      (by rw [p.left,p.right]; exact .inr rfl)
  have w₀ := Fan.scaled (i:=cap.first) hh h
  rw [show cash cap.price * factor cap.first (1/10) = 0.09059 by norm_num [cash,cap,factor]] at w₀
  simp only [cash_add] at w₀
  linarith only [u,v,s,t,w₀]

#print axioms entries
#print axioms unit_center
#print axioms balances
#print axioms records
#print axioms angles
#print axioms payments
#print axioms independent
#print axioms budget
#print axioms compatible
end FanExamples
