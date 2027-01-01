theory Two_Image_Planes
  imports Pure_Pairs
begin

section \<open>The images of two vectors with equal systems\<close>

text \<open>Let $a\perp b$ be unit vectors with $aa^*-bb^*\in N_3$. There is an isometry $U$ from $L=\mathcal Ka$ to $L'=\mathcal Kb$ with
$U(Ma)=Mb$ for $M\in\mathcal K$, and $pq^*-(Up)(Uq)^*\in N_2$ for $p,q\in L$. If $S_1$ is irreducible, $L$ and $L'$ are planes, and
$\mathcal KL$ and $\mathcal KL'$ lie in planes.\<close>

definition image_of :: "('k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd) \<Rightarrow> complex ^ 'd \<Rightarrow> (complex ^ 'd) set" where
  "image_of A a = (\<lambda>M. M *v a) ` kraus_space A"

lemma image_of_span: "vec.span (range (\<lambda>i. A i *v a)) = image_of A a"
proof
  have "vec.subspace (image_of A a)"
    unfolding image_of_def
  proof (rule vec.subspaceI)
    show "0 \<in> (\<lambda>M. M *v a) ` kraus_space A" using mspace.subspace_0[OF subspace_kraus_space, of A] by (intro image_eqI[of _ _ 0]) simp_all
    show "x + y \<in> (\<lambda>M. M *v a) ` kraus_space A" if "x \<in> (\<lambda>M. M *v a) ` kraus_space A" "y \<in> (\<lambda>M. M *v a) ` kraus_space A" for x y
      using that kraus_space_add[of _ A] by (auto simp: matrix_vector_linear(1)[symmetric])
    show "c *s x \<in> (\<lambda>M. M *v a) ` kraus_space A" if "x \<in> (\<lambda>M. M *v a) ` kraus_space A" for c x
      using that kraus_space_scale[of _ A] by (auto simp: matrix_vector_linear(2)[symmetric])
  qed
  thus "vec.span (range (\<lambda>i. A i *v a)) \<subseteq> image_of A a" by (intro vec.span_minimal) (auto simp: image_of_def kraus_in_space)
  have "M *v a \<in> vec.span (range (\<lambda>i. A i *v a))" if "M \<in> kraus_space A" for M
    using that by (induction rule: kraus_space_induct) (simp_all add: matrix_vector_linear vec.span_zero vec.span_add vec.span_scale vec.span_base)
  thus "image_of A a \<subseteq> vec.span (range (\<lambda>i. A i *v a))" by (auto simp: image_of_def)
qed

lemma subspace_image_of: "vec.subspace (image_of A a)"
  unfolding image_of_span[symmetric] by (rule vec.subspace_span)

lemma proper_normal:
  fixes X :: "(complex ^ 'd::finite) set"
  assumes "vec.span X \<noteq> UNIV"
  shows "\<exists>n. n \<noteq> 0 \<and> (\<forall>v\<in>vec.span X. cinner n v = 0)"
proof -
  obtain a where "a \<notin> vec.span X" using assms by blast
  then obtain q where q: "\<forall>x\<in>X. cinner q x = 0" "cinner q a = 1" using orthogonal_component by blast
  have "vec.span X \<subseteq> {v. cinner q v = 0}" by (rule vec.span_minimal) (use q(1) in \<open>auto simp: vec.subspace_def cinner_plus cinner_scale_right\<close>)
  thus ?thesis using q(2) by (intro exI[of _ q]) auto
qed

lemma trace_outer_diff: "trace (M ** (outer a b - outer c d) ** adj N) = cinner (N *v b) (M *v a) - cinner (N *v d) (M *v c)"
  for M N :: "complex ^ 'd::finite ^ 'd"
  by (simp add: mult_diff sandwich_outer trace_sub trace_outer)

lemma sandwich_outer_diff: "outer (M *v a) (N *v b) - outer (M *v c) (N *v d) = M ** (outer a b - outer c d) ** adj N"
  for M N :: "complex ^ 'd::finite ^ 'd"
  by (simp only: mult_diff sandwich_outer)

lemma image_planes:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes act: "active A" and ab: "a \<noteq> 0" "\<And>c. b \<noteq> c *s a" and D: "outer a a - outer b b \<in> complement A 3"
  shows "\<exists>n m. n \<noteq> 0 \<and> m \<noteq> 0 \<and> (\<forall>v. v \<in> image_of A a \<longleftrightarrow> cinner n v = 0) \<and> (\<forall>v\<in>image_of A a. \<forall>M\<in>kraus_space A. cinner m (M *v v) = 0)"
proof -
  note ch = activeD(1)[OF act] and irr = activeD(2)[OF act]
  have S: "Suc 2 = 3" "Suc 1 = 2" by simp_all
  have D2: "outer (A i *v a) (A j *v a) - outer (A i *v b) (A j *v b) \<in> complement A 2" for i j
    unfolding sandwich_outer_diff by (rule kraus_space_image[of _ A 2, unfolded S, OF D kraus_in_space kraus_in_space])
  have D1: "outer (A i *v a) (A j *v a) - outer (A i *v b) (A j *v b) \<in> complement A 1" for i j
    using D2 complement_decreasing[OF ch, of 1 2] by auto
  have nb: "\<not> (\<forall>i. A i *v b = c *s (A i *v a))" for c
  proof
    assume h: "\<forall>i. A i *v b = c *s (A i *v a)"
    have "b = c *s a" by (rule equal_on_kraus_space[OF ch]) (unfold matrix_vector_linear, rule spec[OF h])
    thus False using ab(2) by blast
  qed
  have f1: "vec.span (range (\<lambda>i. A i *v a)) \<noteq> UNIV"
  proof
    assume "vec.span (range (\<lambda>i. A i *v a)) = UNIV"
    hence "\<exists>c. \<forall>i. A i *v b = c *s (A i *v a)" by (rule full_family[OF ch irr, where x = "\<lambda>i. A i *v a" and y = "\<lambda>i. A i *v b", OF D1])
    thus False using nb by blast
  qed
  have "vec.span (range (\<lambda>p. A (fst p) *v (A (snd p) *v a))) \<noteq> UNIV"
  proof
    assume f: "vec.span (range (\<lambda>p. A (fst p) *v (A (snd p) *v a))) = UNIV"
    have "outer (A (fst p) *v (A (snd p) *v a)) (A (fst q) *v (A (snd q) *v a)) - outer (A (fst p) *v (A (snd p) *v b)) (A (fst q) *v (A (snd q) *v b)) \<in> complement A 1" for p q
      unfolding sandwich_outer_diff[of "A (fst p)" _ "A (fst q)"] by (rule kraus_space_image[of _ A 1, unfolded S, OF D2 kraus_in_space kraus_in_space])
    from full_family[OF ch irr this f] obtain c where c: "\<And>p. A (fst p) *v (A (snd p) *v b) = c *s (A (fst p) *v (A (snd p) *v a))" by blast
    have "A i *v b = c *s (A i *v a)" for i
      by (rule equal_on_kraus_space[OF ch]) (unfold matrix_vector_linear, rule c[of "(_, i)", simplified])
    thus False using nb by blast
  qed
  from proper_normal[OF this] obtain m where m0: "m \<noteq> 0" "\<forall>v\<in>vec.span (range (\<lambda>p. A (fst p) *v (A (snd p) *v a))). cinner m v = 0" by blast
  have m: "m \<noteq> 0" "cinner m (A i *v (A j *v a)) = 0" for i j
    using m0(1) bspec[OF m0(2) vec.span_base[OF rangeI[of _ "(i, j)"]]] by simp_all
  have m2: "cinner m (M *v (N *v a)) = 0" if MN: "M \<in> kraus_space A" "N \<in> kraus_space A" for M N
  proof -
    have 1: "cinner m (M *v (A j *v a)) = 0" for j
      using MN(1) by (induction rule: kraus_space_induct) (simp_all add: matrix_vector_linear cinner_plus cinner_scale_right m(2))
    show ?thesis using MN(2) by (induction rule: kraus_space_induct) (simp_all add: matrix_vector_linear cinner_plus cinner_scale_right 1)
  qed
  from proper_normal[OF f1] obtain n where n: "n \<noteq> 0" "\<And>v. v \<in> image_of A a \<Longrightarrow> cinner n v = 0" unfolding image_of_span by blast
  have "\<exists>M\<in>kraus_space A. \<exists>N\<in>kraus_space A. M *v a \<noteq> 0 \<and> (\<forall>c. N *v a \<noteq> c *s (M *v a))"
  proof (rule ccontr)
    assume "\<not> ?thesis"
    then obtain a' where a': "pure_image A a a'" using line_or_two[OF ch ab(1)] by blast
    obtain U :: "complex ^ 3 ^ 3" where U: "\<And>i. U *v (A i *v a) = A i *v b"
    proof -
      have "trace (outer (A i *v a) (A j *v a) - outer (A i *v b) (A j *v b)) = 0" for i j by (rule complement_traceless[OF ch D1])
      hence "cinner (A j *v b) (A i *v b) = cinner (A j *v a) (A i *v a)" for i j by (simp add: trace_sub trace_outer)
      from equal_gram_matrices[of "\<lambda>i. A i *v b" "\<lambda>i. A i *v a", OF this] show ?thesis using that by blast
    qed
    have U': "U *v (M *v a) = M *v b" if "M \<in> kraus_space A" for M
      using that by (induction rule: kraus_space_induct) (simp_all add: matrix_vector_linear U)
    show False
    proof (rule proportional_images[OF act ab, where l = "\<lambda>M. cinner a' (M *v a)" and u' = a' and v' = "U *v a'"])
      fix M assume M: "M \<in> kraus_space A"
      show 1: "M *v a = cinner a' (M *v a) *s a'" by (rule pure_imageD(3)[OF a' M])
      show "M *v b = cinner a' (M *v a) *s (U *v a')" unfolding U'[OF M, symmetric] by (subst 1) (simp only: matrix_vector_linear)
    qed (simp_all add: image_functional)
  qed
  then obtain M N where MN: "M \<in> kraus_space A" "N \<in> kraus_space A" "M *v a \<noteq> 0" "\<And>c. N *v a \<noteq> c *s (M *v a)" by blast
  have in_L: "M *v a \<in> image_of A a" "N *v a \<in> image_of A a" using MN by (simp_all add: image_of_def)
  have "v \<in> image_of A a" if v: "cinner n v = 0" for v
  proof -
    obtain x y where "v = x *s (M *v a) + y *s (N *v a)" using spanned_by_two[OF n(1) n(2)[OF in_L(1)] n(2)[OF in_L(2)] v MN(3,4)] by blast
    thus ?thesis using in_L subspace_image_of[of A a] by (simp add: vec.subspace_add vec.subspace_scale)
  qed
  thus ?thesis using n m(1) m2 by (intro exI[of _ n] exI[of _ m]) (auto simp: image_of_def)
qed

lemma image_isometry:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes ch: "channel A" and D: "outer a a - outer b b \<in> complement A 3"
  shows "\<exists>U :: complex ^ 3 ^ 3. (\<forall>M\<in>kraus_space A. U *v (M *v a) = M *v b) \<and>
    (\<forall>p\<in>image_of A a. \<forall>q\<in>image_of A a. cinner (U *v p) (U *v q) = cinner p q \<and> outer p q - outer (U *v p) (U *v q) \<in> complement A 2)"
proof -
  have S: "Suc 2 = 3" by simp
  have F: "outer (M *v a) (N *v a) - outer (M *v b) (N *v b) \<in> complement A 2" if "M \<in> kraus_space A" "N \<in> kraus_space A" for M N
    unfolding sandwich_outer_diff by (rule kraus_space_image[of _ A 2, unfolded S, OF D that])
  have G: "cinner (N *v b) (M *v b) = cinner (N *v a) (M *v a)" if "M \<in> kraus_space A" "N \<in> kraus_space A" for M N
    using complement_traceless[OF ch F[OF that]] by (simp add: trace_sub trace_outer)
  obtain U :: "complex ^ 3 ^ 3" where U: "\<And>i. U *v (A i *v a) = A i *v b"
    using equal_gram_matrices[of "\<lambda>i. A i *v b" "\<lambda>i. A i *v a", OF G[OF kraus_in_space kraus_in_space]] by blast
  have U': "U *v (M *v a) = M *v b" if "M \<in> kraus_space A" for M
    using that by (induction rule: kraus_space_induct) (simp_all add: matrix_vector_linear U)
  show ?thesis by (intro exI[of _ U]) (auto simp: image_of_def U' F G)
qed

end
