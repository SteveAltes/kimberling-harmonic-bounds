(* Final two squeeze arguments and a single statement of Theorem 1. *)
Require Export Gap.
Open Scope R_scope.

Lemma shifted_zero (a : R) (ha : -1 <= a) :
    is_lim_seq (fun n => / (tt n + a)) 0.
Proof.
  assert (L : is_lim_seq (fun n => tt n + a) p_infty).
  { refine (is_lim_seq_le_p_loc INR _ _ is_lim_seq_INR).
    exists 1%nat. intros n hn.
    pose proof (le_INR _ _ hn) as H.
    change (1 <= INR n) in H. rewrite tt_eq. nra. }
  exact (is_lim_seq_inv _ _ L (ltac:(discriminate))).
Qed.
Lemma small (a d : R) (ha : -1 <= a) :
  is_lim_seq (fun n => d/(tt n + a)) 0.
Proof.
  pose proof (is_lim_seq_mult' _ _ _ _ (is_lim_seq_const d)
    (shifted_zero a ha)) as k. rewrite Rmult_0_r in k. exact k.
Qed.
Lemma ends (a : R) (ha : -1 <= a) :
  is_lim_seq (fun n => b0 + c1/(tt n + a)) b0.
Proof.
  pose proof (is_lim_seq_plus' _ _ _ _ (is_lim_seq_const b0)
    (small _ c1 ha)) as k. rewrite Rplus_0_r in k. exact k.
Qed.
Lemma scaled_ends (a : R) (ha : -1 <= a) :
  is_lim_seq (fun n => tt n * (b0 + c1/(tt n + a) - b0)) c1.
Proof.
  pose proof (is_lim_seq_minus' _ _ _ _ (is_lim_seq_const c1)
    (small _ (a*c1) ha)) as k. rewrite Rminus_0_r in k.
  eapply is_lim_seq_ext_loc; [|exact k]. exists 1%nat.
  intros n hn. pose proof (tt_ge n hn). field. lra.
Qed.
Theorem remainder_limit : is_lim_seq rest b0.
Proof.
  refine (is_lim_seq_le_le_loc _ _ _ _ _ (ends 2 (ltac:(lra)))
    (ends (-1) (ltac:(lra)))).
  exists 1%nat. intros n hn. pose proof (remainder_bounds _ hn) as h.
  replace (tt n + -1) with (tt n-1) by lra. unfold left,right in h. lra.
Qed.
Theorem scaled_limit :
  is_lim_seq (fun n => tt n*(rest n - b0)) c1.
Proof.
  refine (is_lim_seq_le_le_loc _ _ _ _ _ (scaled_ends 2 (ltac:(lra)))
    (scaled_ends (-1) (ltac:(lra)))).
  exists 1%nat. intros n hn. pose proof (remainder_bounds _ hn) as h.
  replace (tt n + -1) with (tt n-1) by lra.
  pose proof (tt_ge _ hn). unfold left,right in h.
  split; apply Rmult_le_compat_l; lra.
Qed.

(* This statement expands the abbreviated constants and both endpoints.
   har 0 = 0, har (S k) = har k + 1/(k+1), and is_lim_seq is the
   Coquelicot notion of convergence. No assumptions about gamma or
   unproved bounds are supplied as hypotheses. *)
Theorem reviewed_theorem :
  is_lim_seq (fun k => har k - ln (INR k)) euler /\
  (forall n, (1 <= n)%nat ->
      0 < gap n /\
      3/5 + (341/350)/(tt n+2) < rest n < 3/5 + (341/350)/(tt n-1) /\
      rest (S n) < rest n /\
      3/5 < rest n < 1 /\
      Int_part (1 / gap n) = Z.of_nat (6*n*(n+1))) /\
  is_lim_seq rest (3/5 : R) /\
  is_lim_seq (fun n => tt n*(rest n - 3/5)) (341/350 : R).
Proof.
  split; [exact ordinary_lim|]. split.
  - intros n hn.
    exact (conj (gap_positive n hn)
      (conj (remainder_bounds n hn)
        (conj (strictly_decreasing n hn)
          (conj (uniform n hn) (floor_identity n hn))))).
  - exact (conj remainder_limit scaled_limit).
Qed.
Print Assumptions reviewed_theorem.
