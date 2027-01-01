theory Sign_Matrix_Six
  imports Main
begin

section \<open>A sign matrix of order six\<close>

text \<open>An antisymmetric $6\times6$ matrix with entries $\pm1$ off the diagonal cannot have orthogonal
rows.  After sign changes of rows and columns the first row is $(0,1,1,1,1,1)$, and the other five
indices carry a tournament.  Orthogonality to the first row says that every vertex wins twice and
loses twice.  Orthogonality of the other rows is then impossible.\<close>

lemma five_vertex_signs:
  fixes p q r s u v w x y z :: int
  assumes "p = 1 \<or> p = -1" "q = 1 \<or> q = -1" "r = 1 \<or> r = -1" "s = 1 \<or> s = -1"
    and "u = 1 \<or> u = -1" "v = 1 \<or> v = -1" "w = 1 \<or> w = -1"
    and "x = 1 \<or> x = -1" "y = 1 \<or> y = -1" "z = 1 \<or> z = -1"
    and row1: "p + q + r + s = 0" and row2: "u + v + w = p" and row3: "x + y = q + u"
    and row4: "z = r + v + x" and row5: "s + w + y + z = 0"
    and o12: "1 + (q * u + r * v + s * w) = 0" and o13: "1 + (r * x + s * y - p * u) = 0"
  shows False
proof -
  have "u * u = 1" "v * v = 1" "w * w = 1" "p * p = 1" using assms(1,5,6,7) by auto
  from assms(1-4) row1 have
    "(p = 1 \<and> q = 1 \<and> r = -1 \<and> s = -1) \<or> (p = 1 \<and> q = -1 \<and> r = 1 \<and> s = -1) \<or> (p = 1 \<and> q = -1 \<and> r = -1 \<and> s = 1)
     \<or> (p = -1 \<and> q = -1 \<and> r = 1 \<and> s = 1) \<or> (p = -1 \<and> q = 1 \<and> r = -1 \<and> s = 1) \<or> (p = -1 \<and> q = 1 \<and> r = 1 \<and> s = -1)"
    by (elim disjE) simp_all
  thus False using row2 row3 row4 row5 o12 o13 assms(5-10) by (elim disjE conjE) simp_all
qed

definition sign_matrix :: "(nat \<Rightarrow> nat \<Rightarrow> int) \<Rightarrow> bool" where
  "sign_matrix S \<longleftrightarrow> (\<forall>i<6. S i i = 0) \<and> (\<forall>i<6. \<forall>j<6. S j i = - S i j) \<and>
     (\<forall>i<6. \<forall>j<6. i \<noteq> j \<longrightarrow> S i j = 1 \<or> S i j = -1)"

lemma no_orthogonal_sign_matrix:
  assumes S: "sign_matrix S"
    and orth: "\<And>i j. i < 6 \<Longrightarrow> j < 6 \<Longrightarrow> i \<noteq> j \<Longrightarrow> (\<Sum>k<6. S i k * S j k) = 0"
  shows False
proof -
  have d: "S i i = 0" if "i < 6" for i using S that by (simp add: sign_matrix_def)
  have a: "S j i = - S i j" if "i < 6" "j < 6" for i j using S that unfolding sign_matrix_def by blast
  have pm: "S i j = 1 \<or> S i j = -1" if "i < 6" "j < 6" "i \<noteq> j" for i j
    using S that unfolding sign_matrix_def by blast
  have six: "(\<Sum>k<6. f k) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5" for f :: "nat \<Rightarrow> int"
    by (simp add: eval_nat_numeral)
  define e where "e i = S 0 i" for i
  have e2: "e i * e i = 1" if "i < 6" "i \<noteq> 0" for i using pm[of 0 i] that unfolding e_def by auto
  define t where "t i j = e i * S i j * e j" for i j
  have t2: "t i j = 1 \<or> t i j = -1" if "i < 6" "j < 6" "i \<noteq> j" "i \<noteq> 0" "j \<noteq> 0" for i j
    using pm[of 0 i] pm[of i j] pm[of 0 j] that unfolding t_def e_def by auto
  have ta: "t j i = - t i j" if "i < 6" "j < 6" for i j using a[OF that] unfolding t_def by simp
  have z: "t i i = 0" if "i < 6" for i using d[OF that] by (simp add: t_def)
  have row: "t i 1 + t i 2 + t i 3 + t i 4 + t i 5 = 0" if i: "i < 6" "i \<noteq> 0" for i
  proof -
    have s: "S i 1 * e 1 + S i 2 * e 2 + S i 3 * e 3 + S i 4 * e 4 + S i 5 * e 5 = 0"
      using orth[of i 0] i d[of 0] by (simp add: six e_def)
    have "t i 1 + t i 2 + t i 3 + t i 4 + t i 5
        = e i * (S i 1 * e 1 + S i 2 * e 2 + S i 3 * e 3 + S i 4 * e 4 + S i 5 * e 5)"
      unfolding t_def by (simp only: distrib_left mult.assoc)
    thus ?thesis unfolding s by simp
  qed
  have rows: "1 + (t i 1 * t j 1 + t i 2 * t j 2 + t i 3 * t j 3 + t i 4 * t j 4 + t i 5 * t j 5) = 0"
    if ij: "i < 6" "i \<noteq> 0" "j < 6" "j \<noteq> 0" "i \<noteq> j" for i j
  proof -
    have t: "t i k * t j k = (e i * e j) * (S i k * S j k)" if "k < 6" "k \<noteq> 0" for k
    proof -
      have "t i k * t j k = (e i * e j) * (S i k * S j k) * (e k * e k)" unfolding t_def by (simp only: mult_ac)
      thus ?thesis unfolding e2[OF that] by simp
    qed
    have "(e i * e j) * (S i 0 * S j 0) = (e i * e i) * (e j * e j)"
      using a[of 0 i] a[of 0 j] ij by (simp add: e_def mult_ac)
    hence o: "(e i * e j) * (S i 0 * S j 0) = 1" using e2 ij by simp
    have s: "S i 0 * S j 0 + S i 1 * S j 1 + S i 2 * S j 2 + S i 3 * S j 3 + S i 4 * S j 4 + S i 5 * S j 5 = 0"
      using orth[of i j] ij by (simp add: six)
    have "1 + (t i 1 * t j 1 + t i 2 * t j 2 + t i 3 * t j 3 + t i 4 * t j 4 + t i 5 * t j 5)
        = (e i * e j) * (S i 0 * S j 0 + S i 1 * S j 1 + S i 2 * S j 2 + S i 3 * S j 3 + S i 4 * S j 4 + S i 5 * S j 5)"
      using t[of 1] t[of 2] t[of 3] t[of 4] t[of 5] o by (simp add: distrib_left)
    thus ?thesis unfolding s by simp
  qed
  show False
  proof (rule five_vertex_signs[of "t 1 2" "t 1 3" "t 1 4" "t 1 5" "t 2 3" "t 2 4" "t 2 5" "t 3 4" "t 3 5" "t 4 5"])
    show "t 1 2 + t 1 3 + t 1 4 + t 1 5 = 0" using row[of 1] z[of 1] by simp
    show "t 2 3 + t 2 4 + t 2 5 = t 1 2" using row[of 2] z[of 2] ta[of 1 2] by simp
    show "t 3 4 + t 3 5 = t 1 3 + t 2 3" using row[of 3] z[of 3] ta[of 1 3] ta[of 2 3] by simp
    show "t 4 5 = t 1 4 + t 2 4 + t 3 4" using row[of 4] z[of 4] ta[of 1 4] ta[of 2 4] ta[of 3 4] by simp
    show "t 1 5 + t 2 5 + t 3 5 + t 4 5 = 0" using row[of 5] z[of 5] ta[of 1 5] ta[of 2 5] ta[of 3 5] ta[of 4 5] by simp
    show "1 + (t 1 3 * t 2 3 + t 1 4 * t 2 4 + t 1 5 * t 2 5) = 0"
      using rows[of 1 2] z[of 1] z[of 2] by simp
    show "1 + (t 1 4 * t 3 4 + t 1 5 * t 3 5 - t 1 2 * t 2 3) = 0"
      using rows[of 1 3] z[of 1] z[of 3] ta[of 2 3] by simp
  qed (rule t2; simp)+
qed

end
