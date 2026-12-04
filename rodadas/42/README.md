# Rodada 42 · Uma família infinita de espinha alternada

Tome a espinha $u\to v\leftarrow w\to z$. Acrescente uma folha que aponta para $v$ e outra que recebe uma seta de $w$. Acrescente ainda $a$ folhas apontando para $u$ e $b$ folhas recebendo de $z$. Para **quaisquer inteiros $a,b\ge0$**, a árvore assim obtida tem $n=a+b+6$ vértices e se imerge em todo torneio de ordem pelo menos $2n-2=2a+2b+10$. O enunciado de Sumner para árvores arbitrárias continua em aberto neste projeto. [Relação de arestas e cardinalidade](Sumner_AlternatingForest.lean) · [Teorema `sumner_by_order`](Sumner_AlternatingSpine.lean)

## Prova

Escreva $r=\max(a,b)$ e $k=n-r-1$. Em um torneio de ordem $2n-2$, se todos os graus de entrada e de saída são pelo menos $k$, adie as $r$ folhas da extremidade que tem mais folhas. O lema geral da rodada 40 imerge a árvore. Trocar as extremidades e inverter todas as setas trata o caso $b>a$.

Se algum vértice tem grau de saída menor que $k$, seu grau de entrada é pelo menos $2n-2-k=n+r-1$. Coloque $v$ nesse vértice. Ao remover $v$, sobram três componentes. Na sua vizinhança de entrada, coloque primeiro a árvore orientada para fora a partir de $w$, com $b+3$ vértices. Depois coloque a estrela com $a$ folhas apontando para $u$ e, por último, a folha isolada que apontava para $v$.

A primeira componente cabe em $2b+5$ vértices, e a vizinhança tem pelo menos esse tamanho, pois $n+r-1=a+b+5+r$. A primeira componente ocupa só $b+3$ vagas. Restam pelo menos $a+2+r$, o que garante as $2a+1$ vagas suficientes para a estrela e permite colocar a folha final. As ligações a $v$ têm o sentido correto porque todos esses vértices estão em sua vizinhança de entrada. Se algum grau de entrada for menor que $k$, a construção inversa fixa $w$ e usa sua vizinhança de saída. Para torneios maiores, basta escolher um subtorneio de ordem $2n-2$.

## Correspondência com o censo e antecedentes

Para $a=b=3$, os rótulos da espinha são $u=0$, $v=1$, $w=5$ e $z=7$. O Lean verificou uma bijeção entre os dois conjuntos de 12 vértices e a equivalência das relações de arestas para todos os pares. Isso recupera o caso 03 da rodada 41 por uma segunda prova, agora como instância de um teorema válido em todas as ordens dessa família. [Equivalência de rótulos e prova](Sumner_SpineLabels.lean)

A construção reutiliza a imersão de arborescências e o lema do projeto para colocar sucessivamente componentes disjuntas. Foram consultados o argumento de florestas adiadas de Mat, a cota de Dross e Havet para arborescências, a descrição dos casos de lagartas de Reid e Wormald e a cota finita de Ai e Lian. Quando $a,b>0$, a árvore tem diâmetro cinco e a espinha muda de sentido. O resultado registrado é uma prova formal para a família especificada. A prioridade bibliográfica desse caso particular permanece indeterminada. [Mat, seção 5](https://doi.org/10.5281/zenodo.24663659) · [Dross e Havet](https://doi.org/10.1016/j.jctb.2021.06.003) · [Casos de Reid e Wormald](https://www.cs.rhul.ac.uk/home/gutin/paperstsp/t1.pdf) · [Ai e Lian](https://arxiv.org/abs/2608.11667)

## Reprodução e próxima lacuna

Na pasta `rodadas/09`, execute `lake env python3 ../34/verify.py ../42`. O Lean 4.8.0 conferiu os axiomas de nove declarações e revalidou 2.331 declarações pelo núcleo. Surgiram apenas `propext`, `Classical.choice` e `Quot.sound`. A auditoria contempla a cardinalidade, a inversão, os dois certificados de grau, a cota em ambas as notações e a identificação do caso rotulado. [Auditoria](Sumner_Audit42.lean) · [Transcrição](verification.log)

O próximo passo é permitir números independentes de folhas também nos dois vértices internos $v$ e $w$ e verificar em quais parâmetros os dois certificados de grau ainda cobrem os casos extremos.

Registro no Left to Solve como [nota pública 1237139](https://lefttosolve.com/api/desk/board?problem=SumnerUniversalTournamentConjecture.sumner_conjecture&since=1237138).
