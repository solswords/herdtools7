type Signal of exception {payload: integer};

func fail() => integer
begin
    throw Signal {payload = 17};
end;

func main() => integer
begin
    var sink: integer = 0;
    if fail() == 0 then
        sink = 1;
    else
        sink = 2;
    end;
    return sink;
end;
