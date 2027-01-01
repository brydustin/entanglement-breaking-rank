theory Rigid_Systems
  imports Split_Systems
begin

section \<open>Rigid reducible systems\<close>

lemma crossing_adj: "adj (outer x r + outer s x) = outer x s + outer r x" for x r s :: "complex ^ 'd::finite"
  by (simp add: adj_add adj_outer add.commute)

lemma crossing_sandwich: "M ** (outer x r + outer s x) ** adj N = outer (M *v x) (N *v r) + outer (M *v s) (N *v x)"
  for M N :: "complex ^ 'd::finite ^ 'd"
  by (simp only: mult_add sandwich_outer)

lemma outer_zeros: "outer 0 q = 0" "outer p 0 = 0" for p q :: "complex ^ 'd::finite"
  by (simp_all add: outer_def vec_eq_iff)

lemma unit_part: "cinner x x = 1 \<Longrightarrow> cinner x (v - cinner x v *s x) = 0" for x v :: "complex ^ 'd::finite"
  by (simp add: cinner_diff cinner_scale_right)

lemma rigid_separated:
  assumes r: "rigid A x" and s: "separated A p q" and o: "cinner x p = 0" "cinner x q = 0"
  shows "p = 0 \<or> q = 0"
proof (rule ccontr)
  assume n: "\<not> ?thesis"
  have "outer p q *v x = 0" "adj (outer p q) *v x = 0" using cinner_zero_flip[OF o(1)] cinner_zero_flip[OF o(2)] by (simp_all add: cinner_outer adj_outer)
  hence z: "outer p q = 0" using r s unfolding rigid_def separated_iff[symmetric] by blast
  have "cinner q q *s p = 0" using arg_cong[OF z, of "\<lambda>M. M *v q"] by (simp add: cinner_outer)
  thus False using n by (simp add: cinner_self_zero)
qed

text \<open>If $\mathcal Kx$ is not a line, then $\dim N_2\le 1$ unless $\mathcal Kx^\perp$ is the line of $x$.\<close>

lemma plane_image_case:
  assumes s: "splits A x" and r: "rigid A x" and np: "\<And>x'. \<not> pure_image A x x'"
    and ne: "\<exists>M\<in>kraus_space A. \<exists>v. cinner x v = 0 \<and> (\<forall>c. M *v v \<noteq> c *s x)"
  shows "mspace.dim (complement A 2) \<le> 2"
proof -
  note ch = splitsD(1)[OF s] and xx = splitsD(2)[OF s] and x0 = splitsD(4)[OF s]
  obtain M1 M2 where M12: "M1 \<in> kraus_space A" "M2 \<in> kraus_space A" "M1 *v x \<noteq> 0" "\<And>c. M2 *v x \<noteq> c *s (M1 *v x)"
    using line_or_two[OF ch x0] np by blast
  obtain w where w: "cinner w w = 1" "\<And>v. cinner (M1 *v x) v = 0 \<Longrightarrow> cinner (M2 *v x) v = 0 \<Longrightarrow> v = cinner w v *s w"
    using common_perp[OF M12(3,4)] by blast
  have im: "N *v p = cinner w (N *v p) *s w" if "N \<in> kraus_space A" "cinner x p = 0" for N p
    by (rule w(2); rule separatedD[OF splitsD(3)[OF s that(2)]]; rule M12 that)
  have wx: "cinner w (M *v x) = 0" if M: "M \<in> kraus_space A" for M
  proof -
    obtain N v where Nv: "N \<in> kraus_space A" "cinner x v = 0" "N *v v \<noteq> 0 *s x" using ne by blast
    have "cinner (M *v x) (N *v v) = 0" by (rule separatedD[OF splitsD(3)[OF s Nv(2)] M Nv(1)])
    hence "cinner w (N *v v) * cinner (M *v x) w = 0" by (subst (asm) im[OF Nv(1,2)]) (simp add: cinner_scale_right)
    moreover have "cinner w (N *v v) \<noteq> 0" using im[OF Nv(1,2)] Nv(3) by (metis vec.scale_zero_left)
    ultimately show ?thesis by (metis cinner_zero_flip mult_eq_0_iff)
  qed
  have wnx: "w \<noteq> c *s x" for c
  proof
    assume c: "w = c *s x"
    have "\<exists>d. N *v p = d *s x" if "N \<in> kraus_space A" "cinner x p = 0" for N p
      using im[OF that] unfolding c by (metis vec.scale_scale)
    thus False using ne by blast
  qed
  have hit: "\<exists>N\<in>kraus_space A. N *v p = w" if p: "cinner x p = 0" "p \<noteq> 0" for p
  proof -
    obtain N where N: "N \<in> kraus_space A" "N *v p \<noteq> 0" using no_common_kernel[OF ch, of p] p(2) by blast
    have "cinner w (N *v p) \<noteq> 0" using im[OF N(1) p(1)] N(2) by (metis vec.scale_zero_left)
    hence "mscale (1 / cinner w (N *v p)) N *v p = w" by (subst matrix_vector_linear, subst im[OF N(1) p(1)]) (simp add: vec.scale_scale)
    thus ?thesis using kraus_space_scale[OF N(1)] by blast
  qed
  have reduce: "\<exists>L\<in>kraus_space A. L *v p = 0 \<and> N = L + mscale (cinner w (N *v p)) T"
    if p: "cinner x p = 0" and T: "T \<in> kraus_space A" "T *v p = w" and N: "N \<in> kraus_space A" for p T N
  proof (intro bexI conjI)
    let ?L = "N - mscale (cinner w (N *v p)) T"
    show "?L \<in> kraus_space A" by (intro kraus_space_diff kraus_space_scale N T(1))
    show "?L *v p = 0" using im[OF N p] by (simp add: matrix_vector_linear T(2))
    show "N = ?L + mscale (cinner w (N *v p)) T" by simp
  qed
  have all: False if h: "\<And>N. N \<in> kraus_space A \<Longrightarrow> \<exists>c. N *v x = c *s y" and y: "y \<noteq> 0" for y
    using pure_imageI[OF x0 y h] np by blast
  have line: False if p: "cinner x p = 0" "p \<noteq> 0" and h: "\<And>B. B \<in> kraus_space A \<Longrightarrow> B *v p = 0 \<Longrightarrow> B *v x = 0" for p
  proof -
    obtain T where T: "T \<in> kraus_space A" "T *v p = w" using hit[OF p] by blast
    have im': "N *v x = cinner w (N *v p) *s (T *v x)" if N: "N \<in> kraus_space A" for N
    proof -
      obtain L where "L \<in> kraus_space A" "L *v p = 0" "N = L + mscale (cinner w (N *v p)) T" using reduce[OF p(1) T N] by blast
      thus ?thesis using h[of L] by (metis add_0 matrix_vector_linear(1,2))
    qed
    have "T *v x \<noteq> 0" using im'[OF M12(1)] M12(3) by auto
    thus False using all[of "T *v x"] im' by blast
  qed
  have sep: "B *v x = 0 \<or> cinner x w = 0 \<and> (\<exists>c. B *v x = c *s x)" if B: "B \<in> kraus_space A" and sp: "separated A w (B *v x)" for B
  proof -
    let ?a = "cinner x w" and ?b = "cinner x (B *v x)"
    let ?q = "w - ?a *s x" and ?t = "B *v x - ?b *s x"
    have o: "cinner x ?q = 0" "cinner x ?t = 0" by (rule unit_part[OF xx])+
    have q0: "?q \<noteq> 0" using wnx[of ?a] by simp
    have rel: "cnj ?a * ?b * cinner (M *v x) (N *v x) + cinner (M *v ?q) (N *v ?t) = 0" if MN: "M \<in> kraus_space A" "N \<in> kraus_space A" for M N
    proof -
      have 1: "cinner (M *v x) (N *v ?t) = 0" by (rule separatedD[OF splitsD(3)[OF s o(2)] MN])
      have 2: "cinner (M *v ?q) (N *v x) = 0" by (rule separatedD[OF separated_sym[OF splitsD(3)[OF s o(1)]] MN])
      have "M *v w = ?a *s (M *v x) + M *v ?q" "N *v (B *v x) = ?b *s (N *v x) + N *v ?t" by (simp_all add: matrix_vector_linear)
      hence "cinner (?a *s (M *v x) + M *v ?q) (?b *s (N *v x) + N *v ?t) = 0" using separatedD[OF sp MN] by simp
      thus ?thesis by (simp only: cinner_plus cinner_scale_left cinner_scale_right 1 2 mult_zero_right mult_zero_left add_0_right add_0_left mult_ac)
    qed
    show ?thesis
    proof (cases "?t = 0")
      case True
      have "cnj ?a * ?b = 0" using rel[OF M12(1) M12(1)] M12(3) unfolding True by (simp add: cinner_self_zero)
      moreover have "B *v x = ?b *s x" using True by simp
      ultimately show ?thesis by (metis complex_cnj_zero_iff mult_eq_0_iff vec.scale_zero_left)
    next
      case False
      have ab: "cnj ?a * ?b \<noteq> 0"
      proof
        assume h: "cnj ?a * ?b = 0"
        have "cinner (M *v ?q) (N *v ?t) = 0" if "M \<in> kraus_space A" "N \<in> kraus_space A" for M N
          using rel[OF that] unfolding h mult_zero_left add_0_left .
        hence "separated A ?q ?t" unfolding separated_def by blast
        thus False using rigid_separated[OF r _ o] q0 False by blast
      qed
      have "N *v x = 0" if N: "N \<in> kraus_space A" "N *v ?t = 0" for N
        using rel[OF N(1) N(1)] ab unfolding N(2) by (simp add: cinner_self_zero)
      thus ?thesis using line[OF o(2) False] by blast
    qed
  qed
  have key: "s' = 0" if W: "outer x r' + outer s' x \<in> complement A 2" and o: "cinner x r' = 0" "cinner x s' = 0" for r' s'
  proof (rule ccontr)
    assume s0: "s' \<noteq> 0"
    have W1: "outer (M *v x) (N *v r') + outer (M *v s') (N *v x) \<in> complement A 1" if "M \<in> kraus_space A" "N \<in> kraus_space A" for M N
      unfolding crossing_sandwich[symmetric] by (rule kraus_space_image[OF _ that]) (use W in \<open>simp add: numeral_2_eq_2\<close>)
    obtain T where T: "T \<in> kraus_space A" "T *v s' = w" using hit[OF o(2) s0] by blast
    have kr: "B *v x = 0 \<or> cinner x w = 0 \<and> (\<exists>c. B *v x = c *s x)" if B: "B \<in> kraus_space A" "B *v r' = 0" for B
    proof (rule sep[OF B(1)])
      have "outer w (B *v x) \<in> complement A 1" using W1[OF T(1) B(1)] unfolding B(2) T(2) by (simp only: outer_zeros add_0_left add_0_right)
      thus "separated A w (B *v x)" unfolding separated_iff .
    qed
    have ks: "\<exists>c. B *v x = c *s x" if B: "B \<in> kraus_space A" "B *v r' = 0" for B using kr[OF B] by (metis vec.scale_zero_left)
    have r0: "r' \<noteq> 0"
    proof
      assume "r' = 0"
      hence "\<exists>c. B *v x = c *s x" if "B \<in> kraus_space A" for B using ks[OF that] by simp
      thus False using all[OF _ x0] by blast
    qed
    have xw: "cinner x w = 0" using line[OF o(1) r0] kr by blast
    have ks': "\<exists>c. B *v x = c *s x" if B: "B \<in> kraus_space A" "B *v s' = 0" for B
    proof -
      obtain T' where T': "T' \<in> kraus_space A" "T' *v r' = w" using hit[OF o(1) r0] by blast
      have "outer (B *v x) w \<in> complement A 1" using W1[OF B(1) T'(1)] unfolding B(2) T'(2) by (simp only: outer_zeros add_0_left add_0_right)
      hence "separated A w (B *v x)" unfolding separated_iff by (rule separated_sym)
      from sep[OF B(1) this] show ?thesis by (metis vec.scale_zero_left)
    qed
    have "\<exists>D\<in>kraus_space A. D *v r' = w \<and> (\<exists>c. D *v x = c *s x)"
    proof -
      have F: "cinner w ((M + N) *v p) = cinner w (M *v p) + cinner w (N *v p)" "cinner w (mscale c M *v p) = c * cinner w (M *v p)" for M N :: "complex ^ 3 ^ 3" and p c
        by (simp_all add: image_functional)
      from functional_split[OF subspace_kraus_space, of "\<lambda>N. cinner w (N *v r')" "\<lambda>N. cinner w (N *v s')" A] F
      consider D where "D \<in> kraus_space A" "cinner w (D *v r') = 1" "cinner w (D *v s') = 0" | k where "\<forall>N\<in>kraus_space A. cinner w (N *v r') = k * cinner w (N *v s')" by blast
      thus ?thesis
      proof cases
        case 1
        have "D *v r' = w" "D *v s' = 0" using im[OF 1(1) o(1)] im[OF 1(1) o(2)] 1(2,3) by simp_all
        thus ?thesis using ks'[OF 1(1)] 1(1) by blast
      next
        case 2
        have "A i *v r' = A i *v (k *s s')" for i
        proof -
          have "A i *v r' = (k * cinner w (A i *v s')) *s w" using im[OF kraus_in_space[of A i] o(1)] unfolding bspec[OF 2 kraus_in_space] .
          also have "\<dots> = k *s (cinner w (A i *v s') *s w)" by (simp only: vec.scale_scale)
          also have "\<dots> = k *s (A i *v s')" by (simp only: im[OF kraus_in_space o(2), symmetric])
          finally show ?thesis unfolding matrix_vector_linear .
        qed
        hence rk: "r' = k *s s'" by (rule equal_on_kraus_space[OF ch])
        have k0: "k \<noteq> 0" using r0 rk by auto
        have Tr: "T *v r' = k *s w" unfolding rk matrix_vector_linear T(2) ..
        let ?y = "T *v x"
        let ?Z = "outer ?y (k *s w) + outer w ?y"
        have Z: "?Z \<in> complement A 1" using W1[OF T(1) T(1)] unfolding Tr T(2) .
        have "cinner x (?Z *v x) = 0" using xw cinner_zero_flip[OF xw]
          by (simp add: matrix_vector_linear cinner_outer cinner_plus cinner_scale_right cinner_scale_left)
        from rigid_crossing(1)[OF s r Z this] have "?Z \<in> crossing x" .
        from crossing_entry[OF this unit_part[OF xx, of ?y] xw]
        have "cinner (?y - cinner x ?y *s x) (?Z *v w) = 0" .
        moreover have "?Z *v w = cnj k *s ?y" using cinner_zero_flip[OF wx[OF T(1)]] by (simp add: matrix_vector_linear cinner_outer cinner_scale_left w(1))
        ultimately have 1: "cinner (?y - cinner x ?y *s x) ?y = 0" using k0 by (simp add: cinner_scale_right)
        have "cinner (?y - cinner x ?y *s x) (?y - cinner x ?y *s x) = 0"
          using 1 cinner_zero_flip[OF unit_part[OF xx, of ?y]] by (simp only: cinner_diff(2) cinner_scale_right) simp
        hence "?y = cinner x ?y *s x" by (simp add: cinner_self_zero)
        hence yc: "\<exists>c. T *v x = c *s x" by blast
        have "mscale (1 / k) T *v r' = w" unfolding matrix_vector_linear Tr using k0 by (simp add: vec.scale_scale)
        moreover have "\<exists>c. mscale (1 / k) T *v x = c *s x" using yc by (metis matrix_vector_linear(2) vec.scale_scale)
        ultimately show ?thesis using kraus_space_scale[OF T(1)] by blast
      qed
    qed
    then obtain D c where D: "D \<in> kraus_space A" "D *v r' = w" "D *v x = c *s x" by blast
    have "\<exists>c. N *v x = c *s x" if N: "N \<in> kraus_space A" for N
    proof -
      obtain L where L: "L \<in> kraus_space A" "L *v r' = 0" "N = L + mscale (cinner w (N *v r')) D" using reduce[OF o(1) D(1,2) N] by blast
      obtain d where "L *v x = d *s x" using ks[OF L(1,2)] by blast
      hence "N *v x = (d + cinner w (N *v r') * c) *s x" by (subst L(3)) (simp add: matrix_vector_linear D(3) vec.scale_scale vec.scale_left_distrib)
      thus ?thesis by blast
    qed
    thus False using all[OF _ x0] by blast
  qed
  show ?thesis
  proof (rule dim_two_functionals[OF subspace_perp, where f = "\<lambda>W. cinner x (W *v x)" and g = "\<lambda>W. cinner x (W *v x)"])
    fix W assume W: "W \<in> complement A 2" "cinner x (W *v x) = 0"
    have W1: "W \<in> complement A 1" by (rule subsetD[OF complement_decreasing[OF ch] W(1)]) simp
    from rigid_crossing(1)[OF s r W1 W(2)] obtain p q where pq: "cinner x p = 0" "cinner x q = 0" "W = outer x p + outer q x" unfolding crossing_def by blast
    have "q = 0" by (rule key[OF _ pq(1,2)]) (use W(1) pq(3) in simp)
    moreover have "p = 0" by (rule key[OF _ pq(2,1)]) (use perp_power_system_adj[OF W(1)] in \<open>simp add: pq(3) crossing_adj\<close>)
    ultimately show "W = 0" unfolding pq(3) by (simp add: outer_def vec_eq_iff)
  qed (simp_all add: image_functional)
qed

end
