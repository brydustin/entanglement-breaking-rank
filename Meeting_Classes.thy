theory Meeting_Classes
  imports Meeting_Planes Parallel_Classes
begin

subsection \<open>Step 2: the planes that are not orthogonal to the common vector\<close>

text \<open>Orthonormal vectors in a space of the right dimension form a basis.\<close>

lemma orthogonal_expansion:
  fixes f :: "'n::finite \<Rightarrow> complex ^ 'd::finite"
  assumes on: "\<And>a b. cinner (f a) (f b) = (if a = b then N a else 0)" and N: "\<And>a. N a \<noteq> 0" and c: "CARD('d) = CARD('n)"
  shows "cinner x y = (\<Sum>a\<in>UNIV. cinner x (f a) * cinner (f a) y / N a)"
proof -
  define F where "F = (\<chi> i a. f a $ i)"
  define H where "H = (\<chi> a i. cnj (f a $ i) / N a)"
  have "(H ** F) $ a $ b = mat 1 $ a $ b" for a b
  proof -
    have "(H ** F) $ a $ b = cinner (f a) (f b) / N a"
      by (simp add: F_def H_def matrix_matrix_mult_def cinner_def sum_divide_distrib)
    thus ?thesis unfolding on using N[of a] by (cases "a = b") (simp_all add: mat_def)
  qed
  hence "H ** F = mat 1" by (simp add: vec_eq_iff)
  hence FF: "F ** H = mat 1" by (rule left_inverse_imp_right_inverse_card[OF c])
  have E: "(\<Sum>a\<in>UNIV. f a $ i * (cnj (f a $ j) / N a)) = (if i = j then 1 else 0)" for i j
    using arg_cong[OF FF, of "\<lambda>A. A $ i $ j"] by (simp add: F_def H_def matrix_matrix_mult_def mat_def)
  have "(\<Sum>a\<in>UNIV. cinner x (f a) * cinner (f a) y / N a) = (\<Sum>a\<in>UNIV. \<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. (cnj (x $ i) * y $ j) * (f a $ i * (cnj (f a $ j) / N a)))"
    unfolding cinner_def sum_product sum_divide_distrib by (simp only: mult_ac times_divide_eq_right)
  also have "\<dots> = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. (cnj (x $ i) * y $ j) * (\<Sum>a\<in>UNIV. f a $ i * (cnj (f a $ j) / N a)))"
    unfolding sum_distrib_left by (rule sum_rotate)
  also have "\<dots> = cinner x y"
    unfolding E cinner_def by (simp add: if_distrib[of "\<lambda>z. _ * z"] cong: if_cong)
  finally show ?thesis ..
qed

definition col :: "complex ^ 2 ^ 'd \<Rightarrow> 2 \<Rightarrow> complex ^ 'd" where
  "col V \<beta> = (\<chi> i. V $ i $ \<beta>)"

lemma cinner_col: "cinner (col A \<alpha>) (col B \<beta>) = (adj A ** B) $ \<alpha> $ \<beta>"
  by (simp add: cinner_def col_def product_entry)

lemma cinner_add_left: "cinner (x + y) z = cinner x z + cinner y z"
  and cinner_add_right: "cinner z (x + y) = cinner z x + cinner z y"
  and cinner_diff_left: "cinner (x - y) z = cinner x z - cinner y z"
  and cinner_diff_right: "cinner z (x - y) = cinner z x - cinner z y"
  by (simp_all add: cinner_def algebra_simps sum.distrib sum_subtractf)

lemma cinner_self_zero: "cinner x x = 0 \<longleftrightarrow> x = 0"
proof
  assume "cinner x x = 0"
  hence "(\<Sum>i\<in>UNIV. complex_of_real ((cmod (x $ i))\<^sup>2)) = 0"
    by (simp only: cinner_def complex_norm_square mult.commute)
  hence "(\<Sum>i\<in>UNIV. (cmod (x $ i))\<^sup>2) = 0" by (simp only: of_real_sum[symmetric] of_real_eq_0_iff)
  thus "x = 0" by (simp add: sum_nonneg_eq_0_iff vec_eq_iff)
qed (simp add: cinner_def)

text \<open>The numbers $\alpha_l$, $\beta_l$ of a plane $l$ with $c_l\ne0$.\<close>

definition plane_beta :: "('k \<Rightarrow> 'k \<Rightarrow> real ^ 3) \<Rightarrow> 'k \<Rightarrow> 'k \<Rightarrow> complex" where
  "plane_beta n i l = Complex (n l i $ 1) (n l i $ 2)"

lemma type_A_products:
  fixes V :: "'k::finite \<Rightarrow> complex ^ 2 ^ 'd::finite"
  assumes M: "meeting_planes V e s n i j" and l: "l \<noteq> i" "l \<noteq> j" and c: "(adj (V i) ** V l) $ 1 $ 1 \<noteq> 0"
  defines "\<alpha> \<equiv> s l i" and "\<beta> \<equiv> plane_beta n i l"
  shows "\<alpha> \<noteq> 0" and "\<alpha>\<^sup>2 + 3 * (cmod \<beta>)\<^sup>2 = 1"
    and "k = i \<or> k = j \<Longrightarrow> cinner (col (V k) 1) (col (V l) 1) = of_real \<alpha>"
    and "k = i \<or> k = j \<Longrightarrow> cinner (col (V k) 1) (col (V l) 2) = cnj \<beta>"
    and "k = i \<or> k = j \<Longrightarrow> cinner (col (V k) 2) (col (V l) 1) = \<beta>"
    and "k = i \<or> k = j \<Longrightarrow> cinner (col (V k) 2) (col (V l) 2) = - of_real (\<alpha> / 3)"
proof -
  note M' = meeting_planesD[OF M]
  note T = two_types[OF M l c]
  show "\<alpha> \<noteq> 0" unfolding \<alpha>_def by (rule T(1))
  have "(n l i $ 1)\<^sup>2 + (n l i $ 2)\<^sup>2 + (n l i $ 3)\<^sup>2 = 1 / 3 + \<alpha>\<^sup>2 / 9"
    using plane_dataD(5)[OF M'(2) l(1)] unfolding \<alpha>_def by (simp add: inner_vec_def sum_3 power2_eq_square)
  thus "\<alpha>\<^sup>2 + 3 * (cmod \<beta>)\<^sup>2 = 1"
    unfolding \<beta>_def plane_beta_def cmod_power2 complex.sel T(2) \<alpha>_def[symmetric] by (simp add: power2_eq_square)
  have e: "e l i = 1" using plane_dataD(2)[OF M'(2) l(1)[symmetric]] M'(8)[OF l(1)] by simp
  have G: "cinner (col (V k) a) (col (V l) b) = pauli_mat (s l i) (n l i) $ a $ b" if "k = i \<or> k = j" for k a b
  proof -
    have "(adj (V i) ** V l) $ a $ b = pauli_mat (s l i) (n l i) $ a $ b"
      unfolding product_swapped[OF M'(2) l(1)] e by simp
    thus ?thesis using that T(3)[of a b] unfolding cinner_col by metis
  qed
  show "k = i \<or> k = j \<Longrightarrow> cinner (col (V k) 1) (col (V l) 1) = of_real \<alpha>"
    "k = i \<or> k = j \<Longrightarrow> cinner (col (V k) 1) (col (V l) 2) = cnj \<beta>"
    "k = i \<or> k = j \<Longrightarrow> cinner (col (V k) 2) (col (V l) 1) = \<beta>"
    "k = i \<or> k = j \<Longrightarrow> cinner (col (V k) 2) (col (V l) 2) = - of_real (\<alpha> / 3)"
    unfolding G pauli_mat_entries T(2) \<alpha>_def \<beta>_def plane_beta_def by (simp_all add: complex_eq_iff)
qed

text \<open>The matrix $V_l^*V_m$ is a multiple of a Hermitian matrix of determinant $-\frac13$.\<close>

lemma pair_cases:
  fixes a b c d :: complex
  assumes e: "cmod e = 1" and n: "n \<bullet> n = 1 / 3 + s\<^sup>2 / 9"
    and G: "a = e * pauli_mat s n $ 1 $ 1" "b = e * pauli_mat s n $ 1 $ 2" "c = e * pauli_mat s n $ 2 $ 1" "d = e * pauli_mat s n $ 2 $ 2"
  shows "c = - cnj b \<Longrightarrow> b \<noteq> 0 \<Longrightarrow> Re a = 0 \<and> Re d = 0"
    and "b = 0 \<Longrightarrow> a = of_real \<epsilon> \<Longrightarrow> \<epsilon> * \<epsilon> = 1 \<Longrightarrow> d = - of_real \<epsilon> / 3"
proof -
  have ee: "e * cnj e = 1" using e by (simp only: complex_norm_square[symmetric]) simp
  let ?q = "Complex (n $ 1) (n $ 2)"
  have G': "a = e * of_real (s / 3 + n $ 3)" "b = e * cnj ?q" "c = e * ?q" "d = e * of_real (s / 3 - n $ 3)"
    unfolding G pauli_mat_entries by (simp_all add: complex_eq_iff)
  show "Re a = 0 \<and> Re d = 0" if "c = - cnj b" "b \<noteq> 0"
  proof -
    have "(e + cnj e) * ?q = 0" using that(1) unfolding G' complex_cnj_mult complex_cnj_cnj by algebra
    moreover have "?q \<noteq> 0" using that(2) unfolding G' by auto
    ultimately have "e + cnj e = 0" by simp
    hence "Re e = 0" by (simp add: complex_eq_iff)
    thus ?thesis unfolding G'(1,4) by simp
  qed
  show "d = - of_real \<epsilon> / 3" if "b = 0" "a = of_real \<epsilon>" "\<epsilon> * \<epsilon> = 1"
  proof -
    have e0: "e \<noteq> 0" using e by auto
    have "?q = 0" using that(1) e0 unfolding G' by simp
    hence "n $ 1 = 0" "n $ 2 = 0" by (simp_all add: complex_eq_iff)
    hence D: "(s / 3 + n $ 3) * (s / 3 - n $ 3) = - 1 / 3"
      using n by (simp add: inner_vec_def sum_3 power2_eq_square algebra_simps)
    define p where "p = s / 3 + n $ 3"
    have "e * of_real p = of_real \<epsilon>" using that(2) unfolding G' p_def .
    hence "of_real (p * p) * (e * cnj e) = of_real (\<epsilon> * \<epsilon>)" by (metis complex_cnj_complex_of_real complex_cnj_mult mult.assoc mult.commute of_real_mult)
    hence "of_real (p * p) = (1 :: complex)" unfolding ee that(3) by simp
    hence pp: "p * p = 1" by (metis of_real_eq_1_iff)
    have "e = e * of_real (p * p)" unfolding pp by simp
    also have "\<dots> = of_real (\<epsilon> * p)" using \<open>e * of_real p = of_real \<epsilon>\<close> by (metis mult.assoc of_real_mult)
    finally have "d = of_real (\<epsilon> * (p * (s / 3 - n $ 3)))" unfolding G'(4) by (simp only: of_real_mult mult.assoc)
    thus ?thesis unfolding p_def D by simp
  qed
qed

lemma frame_vectors:
  assumes F: "plane_frame (V :: 'k::finite \<Rightarrow> complex ^ 2 ^ 'd::finite)"
  shows "(\<Sum>k\<in>UNIV. cinner x (col (V k) \<beta>) * cnj (cinner z (col (V k) \<beta>'))) = (if \<beta> = \<beta>' then of_nat CARD('d) * cinner x z else 0)"
proof -
  have "(\<Sum>k\<in>UNIV. cinner x (col (V k) \<beta>) * cnj (cinner z (col (V k) \<beta>')))
      = (\<Sum>k\<in>UNIV. \<Sum>p\<in>UNIV. \<Sum>q\<in>UNIV. (cnj (x $ p) * z $ q) * (V k $ p $ \<beta> * cnj (V k $ q $ \<beta>')))"
    unfolding cinner_def col_def vec_lambda_beta cnj_sum complex_cnj_mult complex_cnj_cnj sum_product by (simp only: mult_ac)
  also have "\<dots> = (\<Sum>p\<in>UNIV. \<Sum>q\<in>UNIV. (cnj (x $ p) * z $ q) * (\<Sum>k\<in>UNIV. V k $ p $ \<beta> * cnj (V k $ q $ \<beta>')))"
    unfolding sum_distrib_left by (rule sum_rotate)
  also have "\<dots> = (if \<beta> = \<beta>' then of_nat CARD('d) * cinner x z else 0)"
    unfolding plane_frameD(2)[OF F] cinner_def sum_distrib_left by (simp add: if_distrib mult_ac cong: if_cong)
  finally show ?thesis .
qed

lemma meeting_products:
  fixes V :: "'k::finite \<Rightarrow> complex ^ 2 ^ 'd::finite"
  assumes M: "meeting_planes V e s n i j"
  shows "cinner (col (V k) a) (col (V k) b) = (if a = b then 1 else 0)"
    and "col (V j) 1 = col (V i) 1" and "cinner (col (V i) 2) (col (V j) 2) = - 1 / 3" and "cinner (col (V j) 2) (col (V i) 2) = - 1 / 3"
proof -
  note M' = meeting_planesD[OF M]
  show "cinner (col (V k) a) (col (V k) b) = (if a = b then 1 else 0)"
    unfolding cinner_col plane_frameD(1)[OF M'(1)] by (simp add: mat_def)
  show "col (V j) 1 = col (V i) 1" by (simp add: col_def common_vector[OF M])
  have "(adj (V i) ** V j) $ 2 $ 2 = - 1 / 3"
    unfolding plane_dataD(6)[OF M'(2) M'(5)] M'(6,7) M'(8)[OF M'(5)[symmetric]] pauli_mat_entries by (simp add: complex_eq_iff)
  thus 1: "cinner (col (V i) 2) (col (V j) 2) = - 1 / 3" unfolding cinner_col .
  show "cinner (col (V j) 2) (col (V i) 2) = - 1 / 3" unfolding cinner_commute[of "col (V j) 2"] 1 by simp
qed

theorem type_A_classes:
  fixes V :: "'k::finite \<Rightarrow> complex ^ 2 ^ 'd::finite"
  assumes M: "meeting_planes V e s n i j"
  defines "A \<equiv> {l. l \<noteq> i \<and> l \<noteq> j \<and> (adj (V i) ** V l) $ 1 $ 1 \<noteq> 0}"
  shows "(\<exists>l m. l \<noteq> m \<and> A = {l, m} \<and> (s l i)\<^sup>2 = 1 \<and> (s m i)\<^sup>2 = 1) \<or>
    (\<exists>l m. l \<in> A \<and> m \<in> A \<and> l \<noteq> m \<and> (s l i)\<^sup>2 + (s m i)\<^sup>2 = 1 \<and>
       of_real (s l i) * plane_beta n i l + of_real (s m i) * plane_beta n i m = 0)"
proof -
  note M' = meeting_planesD[OF M] and P = meeting_products[OF M]
  let ?a = "\<lambda>l. col (V l) 1" and ?b = "\<lambda>l. col (V l) 2" and ?\<alpha> = "\<lambda>l. complex_of_real (s l i)" and ?\<beta> = "plane_beta n i"
  define v u u' where "v = ?a i" and "u = ?b i" and "u' = ?b j"
  have fA: "finite A" by simp
  note T0 = type_A_products[OF M]
  have T: "s l i \<noteq> 0" "(s l i)\<^sup>2 + 3 * (cmod (?\<beta> l))\<^sup>2 = 1" "cinner v (?a l) = ?\<alpha> l" "cinner v (?b l) = cnj (?\<beta> l)"
    "cinner u (?a l) = ?\<beta> l" "cinner u' (?a l) = ?\<beta> l" "cinner u (?b l) = - (?\<alpha> l / 3)" "cinner u' (?b l) = - (?\<alpha> l / 3)" if "l \<in> A" for l
    using that T0[of l] unfolding A_def v_def u_def u'_def by simp_all
  have uv: "cinner v v = 1" "cinner u u = 1" "cinner u' u' = 1" "cinner v u = 0" "cinner u v = 0" "cinner v u' = 0" "cinner u' v = 0"
    "cinner u u' = - 1 / 3" "cinner u' u = - 1 / 3"
    unfolding v_def u_def u'_def using P(1)[of j] P(1)[of i] P(1)[of j 1 2, unfolded P(2)] P(1)[of j 2 1, unfolded P(2)] P(2,3,4) by simp_all
  have S2: "(\<Sum>l\<in>A. (s l i)\<^sup>2) = 2" and S: "\<And>z. cinner z u = 0 \<Longrightarrow> cinner z u' = 0 \<Longrightarrow> (\<Sum>l\<in>A. ?\<alpha> l * cnj (cinner z (?b l))) = 0"
  proof -
    have R: "(\<Sum>k\<in>UNIV. f k) = f i + f j + (\<Sum>l\<in>A. f l)" if "\<And>k. k \<notin> A \<Longrightarrow> k \<noteq> i \<Longrightarrow> k \<noteq> j \<Longrightarrow> f k = 0" for f :: "'k \<Rightarrow> complex"
      unfolding sum_split_two[OF M'(5)] by (rule arg_cong[where f = "\<lambda>x. _ + x"], rule sum.mono_neutral_right) (use that in \<open>auto simp: A_def\<close>)
    have z0: "cinner v (?a k) = 0" if "k \<notin> A" "k \<noteq> i" "k \<noteq> j" for k
      using that unfolding A_def v_def cinner_col by simp
    have "(\<Sum>k\<in>UNIV. cinner v (?a k) * cnj (cinner v (?a k))) = 4"
      unfolding frame_vectors[OF M'(1)] uv M'(3) by simp
    hence "(\<Sum>l\<in>A. cinner v (?a l) * cnj (cinner v (?a l))) = 2"
      by (subst (asm) R) (simp_all add: z0 uv v_def[symmetric] P(2))
    hence "(\<Sum>l\<in>A. complex_of_real ((s l i)\<^sup>2)) = of_real 2" by (simp add: T power2_eq_square)
    thus "(\<Sum>l\<in>A. (s l i)\<^sup>2) = 2" by (simp only: of_real_sum[symmetric] of_real_eq_iff)
    fix z assume z: "cinner z u = 0" "cinner z u' = 0"
    have "(\<Sum>k\<in>UNIV. cinner v (?a k) * cnj (cinner z (?b k))) = 0" unfolding frame_vectors[OF M'(1)] by simp
    hence "(\<Sum>l\<in>A. cinner v (?a l) * cnj (cinner z (?b l))) = 0"
      by (subst (asm) R) (simp_all add: z0 z u_def[symmetric] u'_def[symmetric])
    thus "(\<Sum>l\<in>A. ?\<alpha> l * cnj (cinner z (?b l))) = 0" by (simp add: T)
  qed
  have "A \<noteq> {}" using S2 by auto
  then obtain l0 where l0: "l0 \<in> A" by blast
  define y where "y = ?b l0 - cnj (?\<beta> l0) *s v + (?\<alpha> l0 / 2) *s (u + u')"
  note Cs = cinner_add_left cinner_add_right cinner_diff_left cinner_diff_right cinner_scale_left cinner_scale_right
  have vy: "cinner v y = 0" "cinner u y = 0" "cinner u' y = 0" unfolding y_def Cs uv T(4,7,8)[OF l0] by simp_all
  have yv: "cinner y v = 0" "cinner y u = 0" "cinner y u' = 0"
    unfolding cinner_commute[of y] vy by simp_all
  have bb: "?\<beta> l * cnj (?\<beta> l) = (1 - (?\<alpha> l)\<^sup>2) / 3" if "l \<in> A" for l
  proof -
    have "(cmod (?\<beta> l))\<^sup>2 = (1 - (s l i)\<^sup>2) / 3" using T(2)[OF that] by simp
    hence "?\<beta> l * cnj (?\<beta> l) = of_real ((1 - (s l i)\<^sup>2) / 3)" unfolding complex_norm_square[symmetric] by (rule arg_cong)
    thus ?thesis by simp
  qed
  have cb: "cinner (?b l) v = ?\<beta> l" "cinner (?a l) v = ?\<alpha> l" "cinner (?a l) u = cnj (?\<beta> l)" "cinner (?a l) u' = cnj (?\<beta> l)"
    "cinner (?b l) u = - (?\<alpha> l / 3)" "cinner (?b l) u' = - (?\<alpha> l / 3)" if "l \<in> A" for l
    unfolding cinner_commute[of "?b l"] cinner_commute[of "?a l"] T(3-8)[OF that] by simp_all
  have yy: "cinner y y = 2 / 3"
  proof -
    have "cinner y y = cinner (?b l0) y - ?\<beta> l0 * cinner v y + ?\<alpha> l0 / 2 * (cinner u y + cinner u' y)"
      by (subst (1) y_def) (simp add: Cs distrib_left)
    also have "\<dots> = cinner (?b l0) y" unfolding vy by simp
    also have "\<dots> = 1 - cnj (?\<beta> l0) * ?\<beta> l0 + ?\<alpha> l0 / 2 * (- (?\<alpha> l0 / 3) + - (?\<alpha> l0 / 3))"
      unfolding y_def Cs cb[OF l0] P(1) by simp
    also have "\<dots> = 1 - ?\<beta> l0 * cnj (?\<beta> l0) - (?\<alpha> l0)\<^sup>2 / 3" by (simp add: power2_eq_square mult.commute)
    also have "\<dots> = 2 / 3" unfolding bb[OF l0] by (simp add: diff_divide_distrib)
    finally show ?thesis .
  qed
  define f :: "4 \<Rightarrow> complex ^ 'd" where "f a = (if a = 1 then v else if a = 2 then u + u' else if a = 3 then u - u' else y)" for a
  define N :: "4 \<Rightarrow> complex" where "N a = (if a = 1 then 1 else if a = 2 then 4 / 3 else if a = 3 then 8 / 3 else 2 / 3)" for a
  have fe: "f 1 = v" "f 2 = u + u'" "f 3 = u - u'" "f 4 = y" and Ne: "N 1 = 1" "N 2 = 4 / 3" "N 3 = 8 / 3" "N 4 = 2 / 3" by (simp_all add: f_def N_def)
  have on: "cinner (f a) (f b) = (if a = b then N a else 0)" for a b
    using exhaust_4[of a] exhaust_4[of b] by (elim disjE) (simp_all add: fe Ne Cs uv vy yv yy)
  have N0: "N a \<noteq> 0" for a using exhaust_4[of a] by (auto simp: Ne)
  have X: "cinner x z = cinner x v * cinner v z + 3 / 4 * (cinner x (u + u') * cinner (u + u') z) + 3 / 8 * (cinner x (u - u') * cinner (u - u') z)
      + 3 / 2 * (cinner x y * cinner y z)" for x z
    using orthogonal_expansion[OF on N0, of x z] M'(3) unfolding sum_4 fe Ne by (simp add: mult_ac)
  define r where "r = complex_of_real (sqrt (3 / 2))"
  have rr: "r * r = 3 / 2" "cnj r = r" by (simp_all add: r_def of_real_mult[symmetric] del: of_real_mult)
  define \<omega> where "\<omega> l = r * cinner y (?b l)" for l
  have ww: "3 / 2 * (cinner (?b l) y * cinner y (?b m)) = cnj (\<omega> l) * \<omega> m" for l m
  proof -
    have "cnj (\<omega> l) * \<omega> m = (r * r) * (cinner (?b l) y * cinner y (?b m))"
      unfolding \<omega>_def complex_cnj_mult rr(2) cinner_commute[of "?b l" y] by (simp only: mult_ac)
    thus ?thesis unfolding rr(1) ..
  qed
  have BB: "cinner (?b l) (?b m) = ?\<beta> l * cnj (?\<beta> m) + ?\<alpha> l * ?\<alpha> m / 3 + cnj (\<omega> l) * \<omega> m" if "l \<in> A" "m \<in> A" for l m
    unfolding X[of "?b l" "?b m"] ww Cs cb[OF that(1)] T(3-8)[OF that(2)] by simp
  have ay: "cinner (?a l) y = 0" if "l \<in> A" for l
  proof -
    have "1 = ?\<alpha> l * ?\<alpha> l + 3 * (?\<beta> l * cnj (?\<beta> l)) + 3 / 2 * (cinner (?a l) y * cinner y (?a l))"
      using X[of "?a l" "?a l"] unfolding Cs cb[OF that] T(3-8)[OF that] P(1) by (simp add: mult_ac)
    moreover have "x * x + 3 * ((1 - x\<^sup>2) / 3) + 3 / 2 * w = 1 + 3 / 2 * w" for x w :: complex by (simp add: power2_eq_square diff_divide_distrib)
    ultimately have "1 = 1 + 3 / 2 * (cinner (?a l) y * cinner y (?a l))" unfolding bb[OF that] by (simp only:)
    hence "cinner (?a l) y * cnj (cinner (?a l) y) = 0" unfolding cinner_commute[of y "?a l"] by simp
    thus ?thesis by simp
  qed
  have AB: "cinner (?a l) (?b m) = ?\<alpha> l * cnj (?\<beta> m) - cnj (?\<beta> l) * ?\<alpha> m" if "l \<in> A" "m \<in> A" for l m
    unfolding X[of "?a l" "?b m"] ay[OF that(1)] Cs cb[OF that(1)] T(3-8)[OF that(2)] by simp
  have AA: "cinner (?a l) (?a m) = ?\<alpha> l * ?\<alpha> m + 3 * (cnj (?\<beta> l) * ?\<beta> m)" if "l \<in> A" "m \<in> A" for l m
    unfolding X[of "?a l" "?a m"] ay[OF that(1)] Cs cb[OF that(1)] T(3-8)[OF that(2)] by simp
  have W: "cnj (\<omega> l) * \<omega> l = 2 / 3" if "l \<in> A" for l
  proof -
    have "1 = ?\<beta> l * cnj (?\<beta> l) + ?\<alpha> l * ?\<alpha> l / 3 + cnj (\<omega> l) * \<omega> l" using BB[OF that that] P(1) by simp
    hence "cnj (\<omega> l) * \<omega> l = 1 - (?\<beta> l * cnj (?\<beta> l) + ?\<alpha> l * ?\<alpha> l / 3)" by (simp add: algebra_simps)
    also have "\<dots> = 2 / 3" unfolding bb[OF that] by (simp add: power2_eq_square diff_divide_distrib)
    finally show ?thesis .
  qed
  have pair: "Re (cnj (\<omega> l) * \<omega> m) = 0 \<or> (\<exists>\<epsilon>. \<epsilon> * \<epsilon> = 1 \<and> s m i = \<epsilon> * s l i \<and> ?\<beta> m = of_real \<epsilon> * ?\<beta> l \<and> \<omega> m = - of_real \<epsilon> * \<omega> l)"
    if l: "l \<in> A" and m: "m \<in> A" and lm: "l \<noteq> m" for l m
  proof -
    note C = pair_cases[OF plane_dataD(1)[OF M'(2) lm] plane_dataD(5)[OF M'(2) lm] plane_dataD(6)[OF M'(2) lm, of 1 1, folded cinner_col]
      plane_dataD(6)[OF M'(2) lm, of 1 2, folded cinner_col] plane_dataD(6)[OF M'(2) lm, of 2 1, folded cinner_col] plane_dataD(6)[OF M'(2) lm, of 2 2, folded cinner_col]]
    have ba: "cinner (?b l) (?a m) = - cnj (cinner (?a l) (?b m))"
      unfolding cinner_commute[of "?b l"] AB[OF l m] AB[OF m l] by (simp add: mult.commute)
    show ?thesis
    proof (cases "cinner (?a l) (?b m) = 0")
      case False
      have "Re (cinner (?a l) (?a m)) = 0" "Re (cinner (?b l) (?b m)) = 0" using C(1)[OF ba False] by blast+
      thus ?thesis unfolding AA[OF l m] BB[OF l m] by (simp add: algebra_simps)
    next
      case True
      define \<epsilon> where "\<epsilon> = s m i / s l i"
      have a: "s m i = \<epsilon> * s l i" using T(1)[OF l] by (simp add: \<epsilon>_def)
      have "?\<alpha> l * cnj (?\<beta> m) = ?\<alpha> l * (of_real \<epsilon> * cnj (?\<beta> l))" using True unfolding AB[OF l m] a by (simp add: mult_ac)
      hence "cnj (?\<beta> m) = of_real \<epsilon> * cnj (?\<beta> l)" using T(1)[OF l] by simp
      hence b: "?\<beta> m = of_real \<epsilon> * ?\<beta> l" by (metis complex_cnj_cnj complex_cnj_complex_of_real complex_cnj_mult)
      have "(s m i)\<^sup>2 + 3 * (cmod (?\<beta> m))\<^sup>2 = (\<epsilon> * \<epsilon>) * ((s l i)\<^sup>2 + 3 * (cmod (?\<beta> l))\<^sup>2)"
        unfolding a b norm_mult norm_of_real power_mult_distrib power2_abs by (simp add: power2_eq_square algebra_simps)
      hence ee: "\<epsilon> * \<epsilon> = 1" unfolding T(2)[OF l] T(2)[OF m] by simp
      have n: "?\<alpha> l * ?\<alpha> l + 3 * (cnj (?\<beta> l) * ?\<beta> l) = 1" using bb[OF l] by (simp add: mult.commute power2_eq_square)
      have "cinner (?a l) (?a m) = of_real \<epsilon> * (?\<alpha> l * ?\<alpha> l + 3 * (cnj (?\<beta> l) * ?\<beta> l))"
        unfolding AA[OF l m] a b of_real_mult by algebra
      hence "cinner (?a l) (?a m) = of_real \<epsilon>" unfolding n by simp
      from C(2)[OF True this ee] have "cinner (?b l) (?b m) = - of_real \<epsilon> / 3" .
      moreover have "cinner (?b l) (?b m) = of_real \<epsilon> * (?\<alpha> l * ?\<alpha> l + 3 * (cnj (?\<beta> l) * ?\<beta> l)) / 3 + cnj (\<omega> l) * \<omega> m"
        unfolding BB[OF l m] a b of_real_mult complex_cnj_mult complex_cnj_complex_of_real by (simp add: field_simps)
      ultimately have "- of_real \<epsilon> / 3 = of_real \<epsilon> * 1 / 3 + cnj (\<omega> l) * \<omega> m" unfolding n by (simp only:)
      hence "cnj (\<omega> l) * \<omega> m = - of_real \<epsilon> / 3 - of_real \<epsilon> * 1 / 3" by (simp only: eq_diff_eq add.commute)
      hence w: "cnj (\<omega> l) * \<omega> m = - of_real \<epsilon> * (2 / 3)" by simp
      have "cnj (\<omega> l) * \<omega> m = cnj (\<omega> l) * (- of_real \<epsilon> * \<omega> l)" unfolding w W[OF l, symmetric] by (simp only: mult_ac)
      moreover have "cnj (\<omega> l) \<noteq> 0" using W[OF l] by auto
      ultimately have "\<omega> m = - of_real \<epsilon> * \<omega> l" using mult_left_cancel by blast
      thus ?thesis using ee a b by blast
    qed
  qed
  have Sw: "(\<Sum>l\<in>A. ?\<alpha> l * \<omega> l) = 0"
  proof -
    have "(\<Sum>l\<in>A. ?\<alpha> l * \<omega> l) = r * cnj (\<Sum>l\<in>A. ?\<alpha> l * cnj (cinner y (?b l)))"
      unfolding \<omega>_def cnj_sum sum_distrib_left by (rule sum.cong[OF refl]) (simp add: mult_ac)
    thus ?thesis unfolding S[OF yv(2,3)] by simp
  qed
  have Sb: "(\<Sum>l\<in>A. ?\<alpha> l * ?\<beta> l) = 0"
    using S[OF uv(4) uv(6)] by (simp add: T)
  show ?thesis by (rule parallel_classes[OF fA T(1) W pair S2 Sw Sb])
qed

subsection \<open>Step 3: there is only one class\<close>

lemma quad_form_entries:
  assumes "Z $ 1 $ 1 = of_real p" "Z $ 1 $ 2 = cnj q" "Z $ 2 $ 1 = q" "Z $ 2 $ 2 = of_real r"
  shows "quad_form Z \<xi> = of_real (p * (cmod (\<xi> $ 1))\<^sup>2 + r * (cmod (\<xi> $ 2))\<^sup>2 + 2 * Re (q * \<xi> $ 1 * cnj (\<xi> $ 2)))"
proof -
  have R: "of_real (2 * Re z) = z + cnj z" for z by (simp add: complex_eq_iff)
  show ?thesis
    unfolding quad_form_def sum_2 assms of_real_add of_real_mult[of p] of_real_mult[of r] complex_norm_square R complex_cnj_mult complex_cnj_cnj
    by algebra
qed

theorem type_A_one_class:
  fixes V :: "'k::finite \<Rightarrow> complex ^ 2 ^ 'd::finite"
  assumes M: "meeting_planes V e s n i j" and T: "vector_condition \<tau> \<xi> \<eta> s n" and t0: "\<tau> \<noteq> 0"
  shows "\<exists>l m. l \<noteq> m \<and> {l. l \<noteq> i \<and> l \<noteq> j \<and> (adj (V i) ** V l) $ 1 $ 1 \<noteq> 0} = {l, m} \<and> (s l i)\<^sup>2 = 1 \<and> (s m i)\<^sup>2 = 1"
proof (rule ccontr)
  assume N: "\<not> ?thesis"
  note M' = meeting_planesD[OF M]
  let ?A = "{l. l \<noteq> i \<and> l \<noteq> j \<and> (adj (V i) ** V l) $ 1 $ 1 \<noteq> 0}" and ?\<beta> = "plane_beta n i"
  from N type_A_classes[OF M] obtain l m where l: "l \<in> ?A" and m: "m \<in> ?A" and lm: "(s l i)\<^sup>2 + (s m i)\<^sup>2 = 1"
    and b: "of_real (s l i) * ?\<beta> l + of_real (s m i) * ?\<beta> m = 0" by blast
  have "l \<noteq> i" "m \<noteq> i" "s l i \<noteq> 0" "s m i \<noteq> 0" "n l i $ 3 = 2 / 3 * s l i" "n m i $ 3 = 2 / 3 * s m i"
    using l m two_types(1,2)[OF M, of l] two_types(1,2)[OF M, of m] by simp_all
  note h = this
  define w where "w = ?\<beta> l / of_real (s m i)"
  have bl: "?\<beta> l = of_real (s m i) * w" using h(4) by (simp add: w_def)
  have "of_real (s m i) * (?\<beta> m + of_real (s l i) * w) = 0" using b unfolding bl by (simp add: algebra_simps)
  hence bm: "?\<beta> m = - of_real (s l i) * w" using h(4) by (simp add: add_eq_0_iff)
  define A where "A z = (cmod (z $ 1))\<^sup>2 - (cmod (z $ 2))\<^sup>2 / 3" for z :: "complex ^ 2"
  define X where "X z = 2 * Re (w * z $ 1 * cnj (z $ 2))" for z :: "complex ^ 2"
  have qe: "quad_form (pauli_mat (s k i) (n k i)) z = of_real (s k i * A z + 2 * Re (?\<beta> k * z $ 1 * cnj (z $ 2)))" if "n k i $ 3 = 2 / 3 * s k i" for k z
    by (subst quad_form_entries[of _ "s k i" "?\<beta> k" "- (s k i / 3)"])
       (simp_all add: pauli_mat_entries that plane_beta_def complex_eq_iff A_def right_diff_distrib)
  have ql: "quad_form (pauli_mat (s l i) (n l i)) z = of_real (s l i * A z + s m i * X z)" for z
    unfolding qe[OF h(5)] X_def bl by (simp add: mult.assoc)
  have qm: "quad_form (pauli_mat (s m i) (n m i)) z = of_real (s m i * A z - s l i * X z)" for z
    unfolding qe[OF h(6)] X_def bm by (simp add: mult.assoc)
  have q0: "quad_form (pauli_mat (s i j) (n i j)) z = of_real (A z)" for z
    by (subst quad_form_entries[of _ 1 0 "- 1 / 3"]) (simp_all add: pauli_mat_entries M'(6,7) complex_eq_iff A_def)
  note C = T[unfolded vector_condition_def, rule_format]
  have 0: "A \<xi> * A \<eta> = \<tau>" using C[OF M'(5)] unfolding q0 of_real_mult[symmetric] of_real_eq_iff .
  have 1: "(s l i * A \<xi> + s m i * X \<xi>) * (s l i * A \<eta> + s m i * X \<eta>) = \<tau>"
    using C[OF h(1)] unfolding ql of_real_mult[symmetric] of_real_eq_iff .
  have 2: "(s m i * A \<xi> - s l i * X \<xi>) * (s m i * A \<eta> - s l i * X \<eta>) = \<tau>"
    using C[OF h(2)] unfolding qm of_real_mult[symmetric] of_real_eq_iff .
  have "((s l i)\<^sup>2 + (s m i)\<^sup>2) * (A \<xi> * A \<eta> + X \<xi> * X \<eta>) = (s l i * A \<xi> + s m i * X \<xi>) * (s l i * A \<eta> + s m i * X \<eta>)
      + (s m i * A \<xi> - s l i * X \<xi>) * (s m i * A \<eta> - s l i * X \<eta>)" by algebra
  hence 3: "X \<xi> * X \<eta> = \<tau>" unfolding lm 0 1 2 by simp
  have "(s l i * A \<xi> + s m i * X \<xi>) * (s l i * A \<eta> + s m i * X \<eta>)
      = (s l i)\<^sup>2 * (A \<xi> * A \<eta>) + (s m i)\<^sup>2 * (X \<xi> * X \<eta>) + s l i * s m i * (A \<xi> * X \<eta> + X \<xi> * A \<eta>)" by algebra
  hence "s l i * s m i * (A \<xi> * X \<eta> + X \<xi> * A \<eta>) = \<tau> - ((s l i)\<^sup>2 + (s m i)\<^sup>2) * \<tau>" unfolding 0 1 3 by (simp add: algebra_simps)
  hence 4: "A \<xi> * X \<eta> + X \<xi> * A \<eta> = 0" unfolding lm using h(3,4) by simp
  have "A \<eta> * ((A \<xi>)\<^sup>2 + (X \<xi>)\<^sup>2) = X \<xi> * (A \<xi> * X \<eta> + X \<xi> * A \<eta>) + A \<xi> * (A \<xi> * A \<eta> - X \<xi> * X \<eta>)" by algebra
  hence "A \<eta> * ((A \<xi>)\<^sup>2 + (X \<xi>)\<^sup>2) = 0" unfolding 4 0 3 by simp
  moreover have "A \<xi> \<noteq> 0" "A \<eta> \<noteq> 0" using 0 t0 by auto
  ultimately show False by (simp add: add_nonneg_eq_0_iff)
qed

end
