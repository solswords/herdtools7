type Signal of exception {payload: integer};

func main() => integer
begin
    try
        throw Signal {payload = 7};
    catch
        when unused: Signal => return 11;
    end;
end;
