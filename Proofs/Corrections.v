(* Euler's constant is constructed in this file, not postulated.
   Statements about index zero are not needed for reciprocal-gap bounds. *)
Require Export Steps.
Open Scope R_scope.

Fixpoint har (n : nat) : R :=
  match n with
  | O => 0
  | S k => har k + / INR (S k)
  end.
Definition ordinary (n : nat) := har n - ln (INR n).
Definition z (n : nat) := / INR n.
Definition nt (n : nat) := (n * S n)%nat.
Definition tt (n : nat) := INR (nt n).
Definition u (n : nat) := / tt n.

Lemma tt_eq (n : nat) : tt n = INR n * (INR n + 1).
Proof. unfold tt, nt. rewrite mult_INR, S_INR. reflexivity. Qed.
Lemma tt_ge (n : nat) (hn : (1<=n)%nat) : 2 <= tt n.
Proof.
  rewrite tt_eq. pose proof (le_INR _ _ hn) as hi.
  change (1 <= INR n) in hi. nra.
Qed.
Lemma tt_next (n : nat) (hn : (1<=n)%nat) : tt n + 4 <= tt (S n).
Proof.
  rewrite !tt_eq, S_INR. pose proof (le_INR _ _ hn) as hi.
  change (1 <= INR n) in hi. nra.
Qed.
Lemma log_basic (x : R) (hx : 0 < x) : ln x <= x - 1.
Proof.
  destruct (Req_dec (ln x) 0) as [h|h].
  - pose proof (exp_ln x hx) as k. rewrite h, exp_0 in k. lra.
  - pose proof (exp_ineq1 _ h) as k. rewrite exp_ln in k by exact hx. lra.
Qed.
Lemma log_below (n : nat) : ln (INR (S n)) <= har n.
Proof.
  induction n as [|n ih].
  - change (ln 1 <= 0). rewrite ln_1. lra.
  - change (ln (INR (S (S n))) <= har n + / INR (S n)).
    assert (a : 0 < INR (S n)) by (apply lt_0_INR; lia).
    assert (b : 0 < INR (S (S n))) by (apply lt_0_INR; lia).
    pose proof (log_basic _ (Rdiv_lt_0_compat _ _ b a)) as k.
    rewrite ln_div in k by assumption.
    assert (v : INR (S (S n)) / INR (S n) - 1 = /INR (S n)).
    { rewrite (S_INR (S n)). field. lra. }
    lra.
Qed.
Lemma ordinary_decr : Un_decreasing (fun n => ordinary (S n)).
Proof.
  intros n. unfold ordinary.
  change (har (S n) + / INR (S (S n)) - ln (INR (S (S n)))
    <= har (S n) - ln (INR (S n))).
  assert (a : 0 < INR (S n)) by (apply lt_0_INR; lia).
  assert (b : 0 < INR (S (S n))) by (apply lt_0_INR; lia).
  pose proof (log_basic _ (Rdiv_lt_0_compat _ _ a b)) as k.
  rewrite ln_div in k by assumption.
  assert (v : INR (S n) / INR (S (S n)) - 1 = - /INR (S (S n))).
  { rewrite (S_INR (S n)). field. lra. }
  lra.
Qed.
Lemma ordinary_lb : has_lb (fun n => ordinary (S n)).
Proof.
  exists 0. intros r [i hi]. subst r. unfold opp_seq, ordinary.
  pose proof (log_below i).
  pose proof (Rinv_0_lt_compat _ (lt_0_INR (S i) (Nat.lt_0_succ i))).
  change (- (har i + / INR (S i) - ln (INR (S i))) <= 0). lra.
Qed.
Definition glimit := decreasing_cv _ ordinary_decr ordinary_lb.
Definition euler : R := proj1_sig glimit.
Lemma ordinary_lim : is_lim_seq ordinary euler.
Proof.
  apply (proj2 (is_lim_seq_incr_1 _ _)).
  apply (proj2 (is_lim_seq_Reals _ _)). exact (proj2_sig glimit).
Qed.

Definition E (n : nat) := ordinary n - euler.
Definition W (n : nat) := har n - (ln (INR n) + ln (INR (S n)))/2 - euler.
Lemma z_lim : is_lim_seq z 0.
Proof.
  exact (is_lim_seq_inv _ _ is_lim_seq_INR (ltac:(discriminate))).
Qed.
Lemma u_lim : is_lim_seq u 0.
Proof.
  pose proof (is_lim_seq_mult' _ _ _ _ z_lim
    (proj1 (is_lim_seq_incr_1 _ _) z_lim)) as L.
  rewrite Rmult_0_l in L. eapply is_lim_seq_ext; [|exact L].
  intros n. unfold u,tt,nt,z. rewrite mult_INR, Rinv_mult. reflexivity.
Qed.
Lemma E_lim : is_lim_seq E 0.
Proof.
  pose proof (is_lim_seq_minus' _ _ _ _ ordinary_lim (is_lim_seq_const euler)) as k.
  rewrite Rminus_diag_eq in k by reflexivity. exact k.
Qed.
Lemma W_lim : is_lim_seq W 0.
Proof.
  pose proof (is_lim_seq_plus' _ _ _ _ E_lim
    (proj1 (is_lim_seq_incr_1 _ _) E_lim)) as K.
  pose proof (is_lim_seq_minus' _ _ _ _ K
    (proj1 (is_lim_seq_incr_1 _ _) z_lim)) as J.
  pose proof (is_lim_seq_div' _ _ _ _ J (is_lim_seq_const 2) (ltac:(lra))) as L.
  replace ((0+0-0)/2) with 0 in L by field.
  eapply is_lim_seq_ext; [| exact L].
  intros n. unfold E, ordinary, W, z. cbn [har]. field.
  pose proof (lt_0_INR (S n) (Nat.lt_0_succ n)). lra.
Qed.

Lemma comparison (a b : nat -> R)
    (la : is_lim_seq a 0) (lb : is_lim_seq b 0)
    (hd : forall n, (1<=n)%nat -> a n - a (S n) < b n - b (S n)) :
    forall n, (1<=n)%nat -> a n < b n.
Proof.
  pose proof (is_lim_seq_minus' _ _ _ _ lb la) as L.
  replace (0-0) with 0 in L by lra.
  apply (proj1 (is_lim_seq_incr_1 _ _)) in L.
  assert (decr : forall k, b (S (S k)) - a (S (S k)) <= b (S k) - a (S k)).
  { intro k. specialize (hd (S k) (ltac:(lia))). lra. }
  intros n hn. pose proof (is_lim_seq_decr_compare _ _ L decr n).
  specialize (hd n hn). lra.
Qed.

Lemma at_zero (p : R -> R) (a : nat -> R) (la : is_lim_seq a 0)
    (hv : p 0 = 0) (hc : continuity_pt p 0) :
    is_lim_seq (fun n => p (a n)) 0.
Proof.
  pose proof (is_lim_seq_continuous p _ _ hc la) as H. rewrite hv in H. exact H.
Qed.
Ltac poly_limit lim :=
  apply at_zero; [exact lim | unfold phi4,plo,tri_lo,tri_hi; field |
    apply derivable_continuous_pt; eexists; apply is_derive_Reals;
    unfold phi4,plo,tri_lo,tri_hi; auto_derive; [exact I | reflexivity]].

Lemma ordinary_step (n : nat) (hn : (1<=n)%nat) :
  plo (z n) - plo (z (S n)) < E n - E (S n) <
  phi4 (z n) - phi4 (z (S n)).
Proof.
  assert (h : 0 < INR n) by (apply lt_0_INR; lia).
  assert (h' : 0 < INR (S n)) by (apply lt_0_INR; lia).
  assert (hz : 0 < z n) by (apply Rinv_0_lt_compat; assumption).
  assert (a : z n/(1+z n) = z (S n)).
  { unfold z. rewrite S_INR. field. split; lra. }
  assert (b : 1 + z n = INR (S n)/INR n).
  { unfold z. rewrite S_INR. field. lra. }
  assert (c : ord_drop (z n) = E n - E (S n)).
  { unfold ord_drop. rewrite a,b, ln_div by assumption.
    unfold E,ordinary,z. cbn [har]. ring. }
  rewrite <- c, <- a. split; [apply ord_lower_step | apply ord_upper_step]; exact hz.
Qed.
Lemma triangle_step (n : nat) (hn : (1<=n)%nat) :
  tri_lo (u n) - tri_lo (u (S n)) < W n - W (S n) <
  tri_hi (u n) - tri_hi (u (S n)).
Proof.
  assert (h : 0 < INR n) by (apply lt_0_INR; lia).
  assert (h' : 0 < INR (S n)) by (apply lt_0_INR; lia).
  assert (h'' : 0 < INR (S (S n))) by (apply lt_0_INR; lia).
  set (x := z (S n)).
  assert (hx : 0 < x) by (apply Rinv_0_lt_compat; assumption).
  assert (a : 1-x = INR n / INR (S n)).
  { unfold x,z. rewrite S_INR. field. lra. }
  assert (b : 1+x = INR (S (S n))/INR (S n)).
  { unfold x,z. rewrite (S_INR (S n)). field. lra. }
  assert (hx' : x < 1) by (pose proof (Rdiv_lt_0_compat _ _ h h'); lra).
  assert (v : x^2/(1-x) = u n).
  { rewrite a. unfold x,z,u,tt,nt. rewrite mult_INR. field. split; lra. }
  assert (w : x^2/(1+x) = u (S n)).
  { rewrite b. unfold x,z,u,tt,nt. rewrite mult_INR. field. split; lra. }
  assert (c : tri_drop x = W n - W (S n)).
  { unfold tri_drop. rewrite a,b,!ln_div by assumption.
    unfold x,z,W. cbn [har]. field. lra. }
  rewrite <- c, <- v, <- w. split;
    [apply tri_lower_step | apply tri_upper_step]; assumption.
Qed.
Theorem ordinary_bounds (n : nat) (hn : (1<=n)%nat) :
  plo (z n) < E n < phi4 (z n).
Proof.
  split.
  - refine (comparison (fun m => plo (z m)) E _ E_lim
      (fun m hm => proj1 (ordinary_step m hm)) n hn).
    poly_limit z_lim.
  - refine (comparison E (fun m => phi4 (z m)) E_lim _
      (fun m hm => proj2 (ordinary_step m hm)) n hn).
    poly_limit z_lim.
Qed.
Theorem triangle_bounds (n : nat) (hn : (1<=n)%nat) :
  tri_lo (u n) < W n < tri_hi (u n).
Proof.
  split.
  - refine (comparison (fun m => tri_lo (u m)) W _ W_lim
      (fun m hm => proj1 (triangle_step m hm)) n hn).
    poly_limit u_lim.
  - refine (comparison W (fun m => tri_hi (u m)) W_lim _
      (fun m hm => proj2 (triangle_step m hm)) n hn).
    poly_limit u_lim.
Qed.
