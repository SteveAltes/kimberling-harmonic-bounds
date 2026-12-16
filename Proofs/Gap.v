(* No conjectural input: only results of Steps and Corrections, Coq's
   standard library and Coquelicot. Conventions: tt n = n*(n+1) as a real. *)
Require Export Corrections.
Open Scope R_scope.

Definition gap (n : nat) := euler + har (nt n) - 2 * har n.
Definition rest (n : nat) := / gap n - 6 * tt n.
Definition b0 := 3 / 5.
Definition c1 := 341 / 350.
Definition lower (t : R) := (210*t^2 - 21*t - 32)/(1260*t^3).
Definition upper (t : R) := (2*t*(210*t^2 - 21*t - 32)+69)/(2520*t^4).
Definition left (t : R) := b0 + c1/(t+2).
Definition right (t : R) := b0 + c1/(t-1).
Lemma gap_id (n : nat) (hn : (1<=n)%nat) : gap n = E (nt n) - 2*W n.
Proof.
  unfold gap,E,ordinary,W,nt.
  rewrite mult_INR, ln_mult by (apply lt_0_INR; lia). field.
Qed.
Lemma gap_bounds (n : nat) (hn : (1<=n)%nat) :
  lower (tt n) < gap n < upper (tt n).
Proof.
  assert (hm : (1<=nt n)%nat) by (unfold nt; nia).
  pose proof (ordinary_bounds _ hm) as ho.
  change (plo (u n) < E (nt n) < phi4 (u n)) in ho.
  pose proof (triangle_bounds _ hn) as hw.
  pose proof (tt_ge n hn) as ht.
  assert (hl : lower (tt n) = plo (u n) - 2 * tri_hi (u n)).
  { unfold lower,plo,u,tri_hi. field. lra. }
  assert (hu : upper (tt n) = phi4 (u n) - 2 * tri_lo (u n)).
  { unfold upper,phi4,plo,u,tri_lo,tri_hi. field. lra. }
  rewrite (gap_id n hn), hl, hu. lra.
Qed.
Lemma lower_pos (t : R) (ht : 2 <= t) : 0 < lower t.
Proof.
  unfold lower. apply Rdiv_lt_0_compat; [nra|].
  apply Rmult_lt_0_compat; [lra | apply pow_lt; lra].
Qed.
Theorem gap_positive (n : nat) (hn : (1<=n)%nat) : 0 < gap n.
Proof.
  exact (Rlt_trans _ _ _ (lower_pos _ (tt_ge n hn)) (proj1 (gap_bounds n hn))).
Qed.
Lemma bound_L (t : R) (ht : 2 <= t) : (6*t + left t)*upper t < 1.
Proof.
  assert (h : 1 - (6*t + left t)*upper t =
    (169302*(t-2)^2 + 421622*(t-2) + 113527)/(882000*t^4*(t+2))).
  { unfold left,b0,c1,upper. field. split; lra. }
  assert (p : 0 < 1 - (6*t + left t)*upper t).
  { rewrite h. apply Rdiv_lt_0_compat; [nra |].
    apply Rmult_lt_0_compat; [|lra].
    apply Rmult_lt_0_compat; [lra | apply pow_lt; lra]. }
  lra.
Qed.
Lemma bound_R (t : R) (ht : 2 <= t) : 1 < (6*t + right t)*lower t.
Proof.
  assert (h : (6*t + right t)*lower t - 1 =
    (57729*(t-2)+111266)/(441000*t^3*(t-1))).
  { unfold right,b0,c1,lower. field. split; lra. }
  assert (p : 0 < (6*t + right t)*lower t - 1).
  { rewrite h. apply Rdiv_lt_0_compat; [lra |].
    apply Rmult_lt_0_compat; [|lra].
    apply Rmult_lt_0_compat; [lra | apply pow_lt; lra]. }
  lra.
Qed.
Theorem remainder_bounds (n : nat) (hn : (1<=n)%nat) :
  left (tt n) < rest n < right (tt n).
Proof.
  pose proof (tt_ge _ hn) as ht.
  destruct (gap_bounds n hn) as [hl hu].
  pose proof (gap_positive _ hn) as hp.
  assert (pl : 0 < 6*tt n + left (tt n)).
  { unfold left,b0,c1. pose proof (Rdiv_lt_0_compat (341/350) (tt n+2)
      (ltac:(lra)) (ltac:(lra))). lra. }
  assert (pr : 0 < 6*tt n + right (tt n)).
  { unfold right,b0,c1. pose proof (Rdiv_lt_0_compat (341/350) (tt n-1)
      (ltac:(lra)) (ltac:(lra))). lra. }
  pose proof (Rlt_trans _ _ _ (Rmult_lt_compat_l _ _ _ pl hu) (bound_L _ ht)) as l.
  pose proof (Rlt_trans _ _ _ (bound_R _ ht) (Rmult_lt_compat_l _ _ _ pr hl)) as r.
  apply (proj1 (Rlt_div_r _ _ _ hp)) in l.
  apply (proj2 (Rlt_div_l _ _ _ hp)) in r.
  rewrite Rdiv_1_l in l,r. unfold rest. lra.
Qed.
Theorem strictly_decreasing (n : nat) (hn : (1<=n)%nat) :
  rest (S n) < rest n.
Proof.
  pose proof (tt_ge _ hn) as ht.
  pose proof (tt_next _ hn) as hs.
  pose proof (proj1 (remainder_bounds n hn)) as l.
  pose proof (proj2 (remainder_bounds (S n) (ltac:(lia)))) as r.
  assert (h : right (tt (S n)) < left (tt n)).
  { unfold right,left,Rdiv. apply Rplus_lt_compat_l.
    apply Rmult_lt_compat_l; [unfold c1; lra |].
    apply Rinv_lt_contravar; [apply Rmult_lt_0_compat; lra | lra]. }
  lra.
Qed.
Lemma first : rest 1 < 1.
Proof.
  assert (k : gap 1 = gap 2 + 1/20).
  { unfold gap,nt. cbn [har Nat.mul Nat.add INR]. field. }
  pose proof (proj1 (gap_bounds 2 (ltac:(lia)))) as l.
  assert (v : lower (tt 2) + 1/20 = 2101/27216).
  { unfold lower. rewrite tt_eq. cbn [INR]. field. }
  assert (p : 1/13 < gap 1) by lra.
  apply (proj1 (Rlt_div_l _ _ _ (ltac:(lra): 13 > 0))) in p.
  assert (q : 1/gap 1 < 13).
  { apply (proj2 (Rlt_div_l _ _ _ (gap_positive 1 (ltac:(lia))))). lra. }
  rewrite Rdiv_1_l in q. unfold rest. rewrite tt_eq. cbn [INR]. lra.
Qed.
Theorem uniform (n : nat) (hn : (1<=n)%nat) : b0 < rest n < 1.
Proof.
  split.
  - pose proof (tt_ge _ hn).
    pose proof (proj1 (remainder_bounds n hn)) as k.
    unfold left in k. pose proof (Rdiv_lt_0_compat c1 (tt n+2)
      (ltac:(unfold c1; lra)) (ltac:(lra))). lra.
  - induction n as [|k ih]; [lia|].
    destruct k as [|k]; [exact first|].
    exact (Rlt_trans _ _ _ (strictly_decreasing (S k) (ltac:(lia)))
      (ih (ltac:(lia)))).
Qed.
Theorem floor_identity (n : nat) (hn : (1<=n)%nat) :
  Int_part (1 / gap n) = Z.of_nat (6*n*(n+1)).
Proof.
  pose proof (uniform n hn) as h. unfold rest,b0 in h.
  assert (a : IZR (Z.of_nat (6*n*(n+1))) = 6 * tt n).
  { rewrite <- INR_IZR_INZ, !mult_INR, plus_INR,tt_eq.
    cbn [INR]. ring. }
  rewrite Rdiv_1_l. unfold Int_part.
  assert (p : (Z.of_nat (6*n*(n+1)) + 1)%Z = up (/gap n)).
  { apply up_tech. rewrite a. lra. rewrite plus_IZR,a. lra. }
  rewrite <- p. lia.
Qed.
