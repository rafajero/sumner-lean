# Rodada 45 · Adiar folhas de dois pais

Um núcleo com $m$ vértices pode receber $r$ folhas em um pai e $s$ em outro, com direções escolhidas separadamente. Formalizamos um critério de extensão que preserva todos os rótulos do núcleo e duas maneiras de escolher as imagens dos pais em um torneio. Com elas, seis das oito classes que escaparam à rodada 44 têm agora teoremas em Lean para **todo torneio de ordem pelo menos 24**.

## Dois conjuntos de vizinhos e a escolha dos pais

Para uma imersão do núcleo já fixada, retire os vértices usados das duas vizinhanças na direção prescrita. Se os conjuntos restantes são $A$ e $B$, basta que $|A|\ge r$, $|B|\ge s$ e $|A\cup B|\ge r+s$. O lema de Hall escolhe as folhas distintas, e `extend` preserva a imagem de cada vértice do núcleo. Vale para pais a qualquer distância e em quaisquer direções. Antes de imergir o restante do núcleo, `reserve` permite acrescentar $m-2$ a cada uma das três exigências, excluídos os dois pais. [Dois conjuntos e transferência](Sumner_TwoLeafPools.lean)

**Pais adjacentes e folhas no mesmo sentido.** Escreva $n=m+r+s$. Em qualquer torneio de ordem pelo menos $2n-2$ com todos os graus de entrada e de saída pelo menos $m-1$, `same_direction` escolhe as imagens dos dois pais e imerge a árvore completa. Em cada ponta da aresta selecionada há pelo menos $n-2$ vizinhos externos no sentido necessário. A partir dessa aresta, `grow_from` imerge o núcleo preservando as duas imagens. Depois de ocupar os outros $m-2$ vértices, ainda há espaço para as $r+s$ folhas. A orientação da aresta entre os pais é livre. [Crescimento a partir de um subgrafo já fixado](Sumner_SeededCore.lean) · [Seleção da aresta](Sumner_TwoParentDegrees.lean)

**Folhas entrando em $x$ e saindo de $y$, com $x\to y$.** No segundo argumento, colocamos o restante da árvore em sucessores de $x$ distintos de $y$. Esses vértices jamais consomem um predecessor de $x$. Se a parte assim colocada tem $h$ vértices, podemos adiar $r$ folhas de entrada de $x$ e $s$ de saída de $y$ quando $d^-(x)\ge r+s$ e $d^+(y)\ge h+s$. É preciso ainda que a vizinhança de saída de $x$, excluído $y$, comporte a parte de ordem $h$. `by_degree_window` combina essa colocação com um certificado de pivô isolado e escolhe as duas pontas no hospedeiro. [Lemas para direções opostas](Sumner_TwoParentBranch.lean)

## As oito classes da rodada 44

A numeração segue a ordem do censo depois de aplicar todos os filtros.

| Classe e inversa | Pais na orientação da primeira | Folhas adiadas | Ordem e cota da parte imersa primeiro | Resultado em ordem 24 |
|---|---|---|---|---|
| 01 e 05 | $0\to1$ | 4 de entrada e 3 de saída | 4 vértices, cota 6 | Ambas formalizadas |
| 02 e 04 | $0\to1$ | 2 de entrada e 3 de saída | 6 vértices, cota 8 | Ambas formalizadas |
| 03 e 06 | $1\to0$ | 2 de entrada e 4 de saída | 5 vértices, cota 8 | Ambas formalizadas |
| 07 e 08 | Seis vértices internos | — | — | Pendentes para a nossa cadeia de certificados |

Para a primeira, a regra com pivô 0 requer quatro predecessores e dez sucessores. Podemos escolher dois vértices distintos que têm pelo menos quatro predecessores e sete sucessores cada. Se algum tem dez sucessores, o pivô basta. Caso contrário, os dois têm de sete a nove sucessores e pelo menos 14 predecessores. Oriente a aresta entre eles como $x\to y$. O corpo nos rótulos $2,10,11,12$ cabe em seis vagas de saída de $x$ fora de $y$ e ocupa quatro. Sobram três sucessores de $y$ e conservam-se os predecessores de $x$. O Lean confere todas as setas originais e as identificações por inversão nos seis casos. [Primeira classe e inversa](Sumner_FirstOrderThirteen.lean) · [Quatro aplicações adicionais](Sumner_MoreOrderThirteen.lean)

A classe 07 tem um sumidouro comum. Ao removê-lo, sobram três estrelas disjuntas de quatro vértices, uma com setas entrando no centro e duas com setas saindo. A classe 08 é sua inversa. Um limite de 12 para essa floresta bastaria, pois qualquer torneio de ordem 24 tem um vértice com pelo menos 12 predecessores. Este é o próximo teste. O teorema 3 de Mat sobre estrelas com sumidouro comum pede uma estrela com pelo menos quatro folhas, e aqui cada estrela tem três. Mat já verificou as árvores dessa ordem por outros certificados. [Florestas adiadas e estrelas de Mat](https://doi.org/10.5281/zenodo.24663659) · [Verificação publicada da ordem 13](https://doi.org/10.5281/zenodo.24636399)

## Reprodução

Na pasta `rodadas/09`, execute `lake env python3 ../34/verify.py ../45`, `python3 ../45/make_pieces.py --check` e `python3 ../45/make_more.py --check`. O Lean 4.8.0 conferiu os axiomas de 16 declarações e revalidou 1.865 declarações pelo núcleo. Apareceram apenas `propext`, `Classical.choice` e `Quot.sound`. Reutilizamos o teorema de Hall finito da Mathlib, os lemas de imersão por pivôs, seleção de graus e colagem do projeto e o resultado sobre pares da rodada 43. [Auditoria](Sumner_Audit45.lean) · [Log](verification.log)

Registro no Left to Solve como [nota pública 1241470](https://lefttosolve.com/api/desk/board?problem=SumnerUniversalTournamentConjecture.sumner_conjecture&since=1241469).
