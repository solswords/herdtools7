type Table of array[[2]] of integer;
var shared: Table;

func revise(snapshot: Table) => integer
begin
    shared[[0]] = 8;
    return snapshot[[0]];
end;

func main() => integer
begin
    shared[[0]] = 3;
    let old = revise(shared);
    assert shared[[0]] == 8;
    return old;
end;
