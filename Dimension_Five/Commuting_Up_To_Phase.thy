theory Commuting_Up_To_Phase
  imports Lines Entanglement_Breaking_Rank.Finite_Test Entanglement_Breaking_Rank.Functions_Of_Matrices
begin

hide_const (open) eucl.det

section \<open>Two unitary matrices that commute up to a phase\<close>

lemma mscale_vector: "mscale c M *v v = c *s (M *v v)"
  by (simp add: vec_eq_iff matrix_vector_mult_def sum_distrib_left mult.assoc)

lemma det_mscale: "det (mscale c M) = c ^ CARD('d) * det M" for M :: "complex ^ 'd::finite ^ 'd"
proof -
  have "mscale c M = mat c ** M" by (simp add: vec_eq_iff matrix_matrix_mult_def mat_def if_distrib if_distribR cong: if_cong)
  moreover have "det (mat c :: complex ^ 'd ^ 'd) = c ^ CARD('d)" by (subst det_diagonal) (simp_all add: mat_def)
  ultimately show ?thesis by (simp add: det_mul)
qed

lemma unitary_cinner: "adj U ** U = mat 1 \<Longrightarrow> cinner (U *v v) (U *v w) = cinner v w" for U :: "complex ^ 'd::finite ^ 'd"
  using cinner_adj_left[of U "U *v v" w] by (simp add: matrix_vector_mul_assoc)

lemma unit_vector_phase: "cinner v v = 1 \<Longrightarrow> cinner (c *s v) (c *s v) = 1 \<Longrightarrow> cmod c = 1"
proof -
  assume "cinner v v = 1" "cinner (c *s v) (c *s v) = 1"
  hence "complex_of_real ((cmod c)\<^sup>2) = 1" unfolding cinner_scale_left cinner_scale_right complex_norm_square by (simp add: mult.commute)
  hence "(cmod c)\<^sup>2 = 1" by (simp only: of_real_eq_1_iff)
  thus ?thesis by (simp add: power2_eq_1_iff) (metis abs_norm_cancel abs_minus_cancel abs_one)
qed

lemma unitary_eigenvector:
  fixes Z :: "complex ^ 'd::finite ^ 'd"
  assumes Z: "adj Z ** Z = mat 1"
  shows "\<exists>v l. cinner v v = 1 \<and> cmod l = 1 \<and> Z *v v = l *s v"
proof -
  have Z': "Z ** adj Z = mat 1" using Z by (simp add: matrix_left_right_inverse)
  have "adj (Z + adj Z) = Z + adj Z" by (simp add: adj_def vec_eq_iff add.commute)
  then obtain U :: "complex ^ 'd ^ 'd" and h where U: "adj U ** U = mat 1" "\<And>i. (Z + adj Z) *v (U *v axis i 1) = h i *\<^sub>R (U *v axis i 1)"
    using hermitian_eigenbasis by blast
  fix i :: 'd
  define v where "v = U *v axis i 1"
  have v1: "cinner v v = 1" using unitary_columns[OF U(1), of i i] unfolding v_def by simp
  define l where "l = complex_of_real (h i)"
  have e: "adj Z *v v = l *s v - Z *v v"
  proof -
    have "Z *v v + adj Z *v v = l *s v" using U(2)[of i] unfolding v_def[symmetric] l_def unfolding matrix_vector_mult_add_rdistrib vec_eq_iff by (simp only: vector_add_component vector_scaleR_component vector_smult_component scaleR_conv_of_real[where 'a = complex] simp_thms)
    thus ?thesis by (simp add: algebra_simps)
  qed
  have q: "Z *v (Z *v v) = l *s (Z *v v) - v"
  proof -
    have "v = Z *v (adj Z *v v)" by (simp add: matrix_vector_mul_assoc Z')
    also have "\<dots> = l *s (Z *v v) - Z *v (Z *v v)" unfolding e by (simp add: matrix_vector_mult_diff_distrib vec.scale)
    finally show ?thesis by (simp add: algebra_simps)
  qed
  define s where "s = csqrt (l * l - 4)"
  define \<alpha> \<beta> where "\<alpha> = (l + s) / 2" and "\<beta> = (l - s) / 2"
  have s: "s * s = l * l - 4" unfolding s_def power2_eq_square[symmetric] by simp
  have ab: "\<alpha> + \<beta> = l" "\<alpha> * \<beta> = 1" using s by (simp_all add: \<alpha>_def \<beta>_def field_simps)
  define w where "w = Z *v v - \<beta> *s v"
  have w: "Z *v w = \<alpha> *s w"
  proof -
    have "Z *v w = l *s (Z *v v) - v - \<beta> *s (Z *v v)" unfolding w_def by (simp add: matrix_vector_mult_diff_distrib vec.scale q)
    also have "\<dots> = \<alpha> *s w" unfolding w_def ab(1)[symmetric] using ab(2) by (simp add: vec_eq_iff algebra_simps)
    finally show ?thesis .
  qed
  have norm: "\<exists>v l. cinner v v = 1 \<and> cmod l = 1 \<and> Z *v v = l *s v" if "cinner u u = 1" "Z *v u = l *s u" for u l
  proof -
    have "cinner (l *s u) (l *s u) = 1" unfolding that(2)[symmetric] unitary_cinner[OF Z] by (rule that(1))
    from unit_vector_phase[OF that(1) this] show ?thesis using that by blast
  qed
  show ?thesis
  proof (cases "w = 0")
    case True
    hence "Z *v v = \<beta> *s v" unfolding w_def by simp
    from norm[OF v1 this] show ?thesis .
  next
    case False
    have "norm_sq w \<noteq> 0"
    proof
      assume "norm_sq w = 0"
      hence "(\<Sum>a\<in>UNIV. w $ a * cnj (w $ a)) = 0" using cinner_self[of w] unfolding cinner_def by (simp add: mult.commute)
      hence "w $ a = 0" for a by (rule sum_cmod_sq_zero)
      thus False using False by (simp add: vec_eq_iff)
    qed
    hence n: "norm_sq w > 0" using norm_sq_nonneg[of w] by simp
    define c where "c = 1 / sqrt (norm_sq w)"
    define u where "u = of_real c *s w"
    have "cinner u u = of_real (c * c * norm_sq w)"
      unfolding u_def cinner_scale_left cinner_scale_right unfolding cinner_self[of w] by simp
    also have "c * c * norm_sq w = 1" using n by (simp add: c_def)
    finally have "cinner u u = 1" by simp
    moreover have "Z *v u = \<alpha> *s u" unfolding u_def vec.scale w by (simp add: vec.scale_scale mult.commute)
    ultimately show ?thesis by (rule norm)
  qed
qed

lemma fifth_root_of_phase: "cmod r = 1 \<Longrightarrow> \<exists>k. cmod k = 1 \<and> k ^ 5 = r"
proof -
  assume "cmod r = 1"
  then obtain a where a: "r = cis a" using complex_norm_eq_1_exp[of r] by (metis cis_conv_exp mult.commute)
  have "cis (a / 5) ^ 5 = cis a" using Complex.DeMoivre[of "a / 5" 5] by simp
  thus ?thesis unfolding a by (intro exI[of _ "cis (a / 5)"]) simp
qed

context
  fixes \<omega> :: "5 \<Rightarrow> complex"
  assumes \<omega>: "clock \<omega>"
begin

lemmas c5 = clock_facts[OF p5 \<omega>]

text \<open>In a suitable orthonormal basis the two matrices are multiples of $X$ and $Z^d$ with $d\neq0$.\<close>

theorem weyl_coordinates:
  fixes A Z :: "complex ^ 5 ^ 5"
  assumes A: "adj A ** A = mat 1" and Z: "adj Z ** Z = mat 1" and q: "q \<noteq> 1" and c: "\<And>v. A *v (Z *v v) = q *s (Z *v (A *v v))"
  shows "\<exists>(T :: complex ^ 5 ^ 5) d m l. adj T ** T = mat 1 \<and> d \<noteq> 0 \<and> cmod m = 1 \<and> cmod l = 1
    \<and> (\<forall>v. T *v (A *v v) = m *s weyl \<omega> (1, 0) (T *v v)) \<and> (\<forall>v. T *v (Z *v v) = l *s weyl \<omega> (0, d) (T *v v))"
proof -
  have cA: "cinner (A *v v) (A *v w) = cinner v w" and cZ: "cinner (Z *v v) (Z *v w) = cinner v w" for v w
    using unitary_cinner A Z by blast+
  have det0: "det M \<noteq> 0" if "adj M ** M = mat 1" for M :: "complex ^ 5 ^ 5"
  proof -
    have "det (adj M) * det M = 1" unfolding det_mul[symmetric] that by simp
    thus ?thesis by auto
  qed
  have "A ** Z = mscale q (Z ** A)" unfolding matrix_eq mscale_vector using c by (simp add: matrix_vector_mul_assoc)
  hence "det A * det Z = q ^ 5 * (det Z * det A)" unfolding det_mul[symmetric] by (simp add: det_mscale)
  hence "q ^ 5 = 1" using det0[OF A] det0[OF Z] by (simp add: mult.commute)
  then obtain b where b: "q = \<omega> b" using fifth_root[OF \<omega>] by blast
  have b0: "b \<noteq> 0" using q c5(3) unfolding b by auto
  define d where "d = - b"
  have d0: "d \<noteq> 0" using b0 by (simp add: d_def)
  have qd: "\<omega> d * q = 1" unfolding b c5(1)[symmetric] d_def by (simp add: c5(3))
  obtain v l where v: "cinner v v = 1" "cmod l = 1" "Z *v v = l *s v" using unitary_eigenvector[OF Z] by blast
  define f where "f n = ((*v) A ^^ n) v" for n
  have f0: "f 0 = v" and fS: "f (Suc n) = A *v f n" for n by (simp_all add: f_def)
  have Zf: "Z *v f n = (l * \<omega> (d * of_nat n)) *s f n" for n
  proof (induction n)
    case 0 show ?case by (simp add: f0 v(3) c5(3))
  next
    case (Suc n)
    have "Z *v (A *v f n) = \<omega> d *s (A *v (Z *v f n))" unfolding c vec.scale_scale qd by simp
    also have "\<dots> = (l * \<omega> (d * of_nat (Suc n))) *s (A *v f n)" unfolding Suc vec.scale vec.scale_scale
      by (simp add: distrib_left c5(1) mult_ac)
    finally show ?case unfolding fS .
  qed
  have f1: "cinner (f n) (f n) = 1" for n by (induction n) (simp_all add: f0 v(1) fS cA)
  have orth: "cinner (f m) (f n) = 0" if "(of_nat m :: 5) \<noteq> of_nat n" for m n
  proof -
    have "cinner (f m) (f n) = cnj (l * \<omega> (d * of_nat m)) * (l * \<omega> (d * of_nat n)) * cinner (f m) (f n)"
      using cZ[of "f m" "f n"] unfolding Zf cinner_scale_left cinner_scale_right by (simp add: mult_ac)
    also have "cnj (l * \<omega> (d * of_nat m)) * (l * \<omega> (d * of_nat n)) = (l * cnj l) * \<omega> (d * (of_nat n - of_nat m))"
    proof -
      have "\<omega> (d * (of_nat n - of_nat m)) = \<omega> (d * of_nat n) * \<omega> (- (d * of_nat m))" unfolding c5(1)[symmetric] by (simp add: algebra_simps)
      thus ?thesis by (simp add: cnj_clock[OF p5 \<omega>] mult_ac)
    qed
    also have "l * cnj l = 1" using complex_norm_square[of l] v(2) by simp
    finally have "(\<omega> (d * (of_nat n - of_nat m)) - 1) * cinner (f m) (f n) = 0" by (simp add: algebra_simps)
    moreover have "d * (of_nat n - of_nat m) \<noteq> (0 :: 5)"
    proof
      assume z: "d * (of_nat n - of_nat m) = (0 :: 5)"
      obtain e where "d * e = 1" using residue_inverse[OF p5 d0] by blast
      hence "of_nat n - of_nat m = (d * (of_nat n - of_nat m)) * e" by (simp add: mult_ac flip: mult.assoc)
      thus False using z that by simp
    qed
    ultimately show ?thesis using c5(4) by simp
  qed
  define idx :: "5 \<Rightarrow> nat" where "idx u = (if u = 0 then 0 else if u = 1 then 1 else if u = 2 then 2 else if u = 3 then 3 else 4)" for u
  have idx: "idx 0 = 0" "idx 1 = 1" "idx 2 = 2" "idx 3 = 3" "idx 4 = 4" by (simp_all add: idx_def)
  have cases5: "P u" if "P 0" "P 1" "P 2" "P 3" "P 4" for P and u :: 5
  proof -
    have "u \<in> {0, 1, 2, 3, 4}" using UNIV_five by blast
    thus ?thesis using that by blast
  qed
  have of_idx: "(of_nat (idx u) :: 5) = u" for u by (rule cases5[of _ u]) (simp_all add: idx)
  have n5: "(5 :: 5) = 0" by simp
  have on: "cinner (f (idx u)) (f (idx w)) = (if u = w then 1 else 0)" for u w using orth[of "idx u" "idx w"] f1 unfolding of_idx by simp
  define F :: "complex ^ 5 ^ 5" where "F = (\<chi> i j. f (idx j) $ i)"
  have "adj F ** F = mat 1" unfolding vec_eq_iff by (simp add: matrix_matrix_mult_def adj_def F_def mat_def on[unfolded cinner_def])
  hence F: "F ** adj F = mat 1" by (simp add: matrix_left_right_inverse)
  have zero: "w = 0" if "\<And>u. cinner (f (idx u)) w = 0" for w
  proof -
    have "adj F *v w = 0" using that unfolding vec_eq_iff by (simp add: matrix_vector_mult_def adj_def F_def cinner_def)
    hence "F *v (adj F *v w) = 0" by simp
    thus ?thesis unfolding matrix_vector_mul_assoc F by simp
  qed
  define r where "r = cinner (f 0) (f 5)"
  have f5: "f 5 = r *s f 0"
  proof -
    have "f 5 - r *s f 0 = 0"
    proof (rule zero)
      fix u
      show "cinner (f (idx u)) (f 5 - r *s f 0) = 0"
      proof (cases "u = 0")
        case True
        thus ?thesis by (simp add: idx cinner_diff_right cinner_scale_right r_def f1)
      next
        case False
        have "cinner (f (idx u)) (f 5) = 0" by (rule orth) (use False in \<open>simp add: of_idx n5\<close>)
        moreover have "cinner (f (idx u)) (f 0) = 0" by (rule orth) (use False in \<open>simp add: of_idx n5\<close>)
        ultimately show ?thesis by (simp add: cinner_diff_right cinner_scale_right)
      qed
    qed
    thus ?thesis by simp
  qed
  have "cmod r = 1" using unit_vector_phase[OF f1[of 0]] f1[of 5] unfolding f5 by blast
  then obtain k where k: "cmod k = 1" "k ^ 5 = r" using fifth_root_of_phase by blast
  have kk: "k * cnj k = 1" using complex_norm_square[of k] k(1) by simp
  define e where "e u = cnj k ^ idx u *s f (idx u)" for u
  have Ae: "A *v e u = k *s e (u + 1)" for u
  proof -
    have n: "(0 :: 5) + 1 = 1" "(1 :: 5) + 1 = 2" "(2 :: 5) + 1 = 3" "(3 :: 5) + 1 = 4" "(4 :: 5) + 1 = 0" by simp_all
    have s: "A *v f 0 = f 1" "A *v f 1 = f 2" "A *v f 2 = f 3" "A *v f 3 = f 4" "A *v f 4 = f 5" unfolding fS[symmetric] by (simp_all add: eval_nat_numeral)
    have p: "k * cnj k = 1" "k * cnj k ^ 2 = cnj k" "k * cnj k ^ 3 = cnj k ^ 2" "k * cnj k ^ 4 = cnj k ^ 3" "cnj k ^ 4 * k ^ 5 = k" using kk by (blast, algebra+)
    show ?thesis by (rule cases5[of _ u]) (simp_all only: e_def n idx vec.scale s f5 k(2)[symmetric] vec.scale_scale p power_0 power_one_right mult_1_right)
  qed
  have Ze: "Z *v e u = (l * \<omega> (d * u)) *s e u" for u unfolding e_def vec.scale Zf of_idx vec.scale_scale by (simp only: mult.commute)
  have eo: "cinner (e u) (e w) = (if u = w then 1 else 0)" for u w
  proof -
    have "k ^ n * cnj k ^ n = 1" for n using kk by (simp flip: power_mult_distrib)
    thus ?thesis unfolding e_def cinner_scale_left cinner_scale_right on by (simp add: mult.commute)
  qed
  define T :: "complex ^ 5 ^ 5" where "T = (\<chi> u j. cnj (e u $ j))"
  have Tv: "(T *v w) $ u = cinner (e u) w" for w u by (simp add: T_def matrix_vector_mult_def cinner_def)
  have "T ** adj T = mat 1" unfolding vec_eq_iff by (simp add: matrix_matrix_mult_def adj_def T_def mat_def eo[unfolded cinner_def])
  hence T1: "adj T ** T = mat 1" by (simp add: matrix_left_right_inverse)
  have "T *v (A *v w) = k *s weyl \<omega> (1, 0) (T *v w)" for w
  proof -
    have "cinner (e u) (A *v w) = k * cinner (e (u - 1)) w" for u
    proof -
      have "cinner (e (u - 1)) w = cnj k * cinner (e u) (A *v w)" unfolding cA[of "e (u - 1)", symmetric] Ae cinner_scale_left by simp
      thus ?thesis using kk by (simp add: mult.assoc[symmetric])
    qed
    thus ?thesis unfolding vec_eq_iff Tv by (simp add: weyl_def Tv c5(3))
  qed
  moreover have "T *v (Z *v w) = l *s weyl \<omega> (0, d) (T *v w)" for w
  proof -
    have "cinner (e u) (Z *v w) = l * \<omega> (d * u) * cinner (e u) w" for u
    proof -
      have "cmod (l * \<omega> (d * u)) = 1" using v(2) c5(2) by (simp add: norm_mult)
      hence 1: "(l * \<omega> (d * u)) * cnj (l * \<omega> (d * u)) = 1" using complex_norm_square[of "l * \<omega> (d * u)"] by simp
      have "cinner (e u) w = cinner (Z *v e u) (Z *v w)" by (rule cZ[symmetric])
      also have "\<dots> = cnj (l * \<omega> (d * u)) * cinner (e u) (Z *v w)" unfolding Ze cinner_scale_left ..
      finally have "cinner (e u) w = cnj (l * \<omega> (d * u)) * cinner (e u) (Z *v w)" .
      thus ?thesis using 1 by (simp only: mult.assoc[symmetric] mult_1)
    qed
    thus ?thesis unfolding vec_eq_iff Tv by (simp add: weyl_def Tv mult.assoc)
  qed
  ultimately show ?thesis using T1 d0 k(1) v(2) by blast
qed

end

end
