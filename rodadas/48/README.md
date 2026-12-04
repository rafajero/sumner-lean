# Rodada 48 · Acrescentar folhas a uma árvore especial de ordem 16

O alvo de Sumner é provar que, para todo $n\ge2$, cada torneio com $2n-2$ vértices contém uma cópia de toda árvore orientada com $n$ vértices. Nesta rodada provamos casos particulares em ordens 17 e 18 e uma família de ordem ilimitada.

Escolhemos `c16-329271849`, uma das 2.506 árvores da ordem 16 tratadas por certificados suplementares de Ahmet Tahir Mat. Ela tem um sumidouro 0, dois centros 1 e 7, cinco folhas de saída em cada centro e três folhas que apontam diretamente para 0. Ambos os centros também apontam para 0. O registro original classifica a árvore como `star-family`. Conferimos a transcrição das 15 setas e os hashes publicados para a lista dos casos residuais e o arquivo de provas. O SHA-256 de `work/round9-n16/final/proofs.jsonl` é `af993c0ae0541227762a835ced0b332d875709715a5a3fdca5c09a84374afb2d`. [Registro da árvore](seed.json) · [Artigo e material de Mat](https://doi.org/10.5281/zenodo.24663659)

| Árvore inicial | Onde acrescentamos uma folha | Reserva de cinco folhas | Outro argumento de grau | Cota do torneio |
|---|---|---:|---:|---:|
| Árvore original de ordem 16 | 16 vértices, nos dois sentidos | 31 | 1 | 32 |
| Extensão de ordem 17 com a seta $16\to0$ | 17 vértices, nos dois sentidos | 33 | 1 | 34 |

Cada linha conta escolhas do vértice rotulado e da direção da nova seta. Em cada ordem, os pais possíveis têm quatro tipos por simetria. Podemos ligar a folha a 0, ao centro de uma estrela, a uma folha dessa estrela ou a uma folha que aponta diretamente para 0. O Lean confere as permutações de rótulos, a conservação das setas e a ligação da nova folha para todas as escolhas. Os teoremas dão uma cópia em **qualquer** torneio de ordem pelo menos 32 ou 34, respectivamente. A segunda linha parte de uma única árvore entre as obtidas na primeira. [Todas as escolhas](extensions.csv) · [Provas](Sumner_LeafTrials.lean) · [Correspondência das duas etapas](Sumner_LeafResults.lean)

**Critério de reserva.** Se $L$ folhas de mesmo sentido podem ser adiadas em um único pai, testamos dois pivôs da árvore de ordem $n$. Um exige apenas predecessores e o outro apenas sucessores, com custo máximo de $n+|L|-1$ cada. Se todos os graus de entrada e saída do torneio são pelo menos $n-|L|-1$, a imersão usa as folhas adiadas. Caso contrário, algum dos dois pivôs tem espaço. Por simetria, podemos escolher os cinco vizinhos foliares de uma estrela que continua intacta. A exceção em cada linha é acrescentar uma seta de 0 para a nova folha. Nesse caso usamos conjuntamente as condições de grau de dois pivôs para cobrir todos os graus de saída possíveis de um vértice com grau de entrada de pelo menos $n-1$. [Critério geral](Sumner_RepeatLeaf.lean)

**Repetição para qualquer ordem.** Para todo $r\ge0$, acrescentar $r$ novas folhas apontando para 0 dá uma árvore de ordem $16+r$ que se imerge em todo torneio de ordem pelo menos $2(16+r)-2$. Ao retirar o sumidouro, essas folhas viram vértices isolados e a cota da floresta anterior aumenta em exatamente $r$ vagas no argumento. A prova conserva todos os 16 rótulos originais e permite qualquer $r$ de uma vez. A família também se enquadra no teorema de estrelas de Mat. Escolhas sucessivas arbitrárias de pai e de sentido, em todas as ordens, continuam em aberto. [Família em Lean](Sumner_IteratedSink.lean)

Para reproduzir a rodada a partir de `rodadas/09`, execute `python3 ../48/make_children.py --check` e `lake env python3 ../34/verify.py ../48`. Reaproveitamos o gerador de certificados da rodada 41, as regras de pivô, as imersões com folhas adiadas do projeto e as operações de listas, conjuntos finitos e imersões da Mathlib.

O próximo teste é fazer as mesmas 32 extensões na árvore `c16-017050511`. Ela é o único caso ao qual Mat atribui o argumento de torneio quase regular. Sua estrutura difere da configuração de duas estrelas desta rodada.

O Lean 4.8.0 compilou os quatro módulos. A auditoria de 13 declarações encontrou somente os axiomas padrão e o núcleo revalidou 2.345 declarações da cadeia de dependências. O gerador reproduziu os certificados e a tabela. [Log](verification.log)

Registro no Left to Solve como [nota pública 1248862](https://lefttosolve.com/api/desk/board?problem=SumnerUniversalTournamentConjecture.sumner_conjecture&since=1248861).
